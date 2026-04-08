
// ============================================================
// NEXUS ACADEMIC PLANNER — Full Stack Scheduling App
// Architecture: Models → DAG Engine → Optimizer → Rebalancer → UI
// ============================================================

import { useState, useEffect, useCallback, useRef, useMemo } from "react";

// ─────────────────────────────────────────────
// SECTION 1: MODELS
// ─────────────────────────────────────────────

const PRIORITY = { LOW: 1, MEDIUM: 2, HIGH: 3, CRITICAL: 4 };
const COGLOAD = { LOW: 1, MEDIUM: 2, HIGH: 3 };
const ENERGY = { LOW: 1, MEDIUM: 2, HIGH: 3 };

const PRIORITY_LABELS = ["", "Low", "Medium", "High", "Critical"];
const COGLOAD_LABELS = ["", "Low", "Medium", "High"];
const ENERGY_LABELS = ["", "Low Energy", "Medium Energy", "High Energy"];

// ─────────────────────────────────────────────
// SECTION 2: DAG ENGINE
// (Topological Sort + Cycle Detection)
// ─────────────────────────────────────────────

function buildDAG(tasks) {
  const graph = {}; // taskId -> [dependsOnIds]
  const reverseGraph = {}; // taskId -> [unlocksIds]
  tasks.forEach((t) => {
    graph[t.id] = t.dependencies || [];
    reverseGraph[t.id] = reverseGraph[t.id] || [];
  });
  tasks.forEach((t) => {
    (t.dependencies || []).forEach((dep) => {
      if (!reverseGraph[dep]) reverseGraph[dep] = [];
      reverseGraph[dep].push(t.id);
    });
  });
  return { graph, reverseGraph };
}

function detectCycles(tasks) {
  const { graph } = buildDAG(tasks);
  const visited = {};
  const inStack = {};
  const cycles = [];

  function dfs(node, path) {
    visited[node] = true;
    inStack[node] = true;
    path.push(node);
    for (const dep of graph[node] || []) {
      if (!visited[dep]) {
        if (dfs(dep, path)) return true;
      } else if (inStack[dep]) {
        const cycleStart = path.indexOf(dep);
        cycles.push(path.slice(cycleStart));
        return true;
      }
    }
    path.pop();
    inStack[node] = false;
    return false;
  }

  for (const t of tasks) {
    if (!visited[t.id]) dfs(t.id, []);
  }
  return cycles;
}

function topoSort(tasks) {
  const { graph } = buildDAG(tasks);
  const inDegree = {};
  const taskMap = {};
  tasks.forEach((t) => {
    inDegree[t.id] = 0;
    taskMap[t.id] = t;
  });
  tasks.forEach((t) => {
    (t.dependencies || []).forEach((dep) => {
      inDegree[t.id] = (inDegree[t.id] || 0) + 1;
    });
  });
  const queue = tasks.filter((t) => inDegree[t.id] === 0).map((t) => t.id);
  const order = [];
  const { reverseGraph } = buildDAG(tasks);
  while (queue.length) {
    const cur = queue.shift();
    order.push(cur);
    (reverseGraph[cur] || []).forEach((next) => {
      inDegree[next]--;
      if (inDegree[next] === 0) queue.push(next);
    });
  }
  return order.map((id) => taskMap[id]).filter(Boolean);
}

// ─────────────────────────────────────────────
// SECTION 3: SCORING FUNCTION
// ─────────────────────────────────────────────

function computeUrgency(task, now) {
  const deadline = new Date(task.deadline).getTime();
  const hoursLeft = Math.max(0, (deadline - now) / 3600000);
  const urgency = hoursLeft < 1 ? 100 : Math.max(0, 100 - Math.log1p(hoursLeft) * 8);
  return urgency;
}

function scoreTask(task, slot, now, completedIds) {
  const deadlineScore = computeUrgency(task, now);
  const priorityScore = task.priority * 25;
  const depReady = (task.dependencies || []).every((d) => completedIds.has(d)) ? 20 : -50;
  const energyMatch =
    slot && task.cognitiveLoad === slot.energy ? 30 : slot && Math.abs(task.cognitiveLoad - slot.energy) === 1 ? 10 : -10;
  const splitBonus = task.splittable ? 5 : 0;
  return deadlineScore + priorityScore + depReady + energyMatch + splitBonus;
}

// ─────────────────────────────────────────────
// SECTION 4: SCHEDULING ENGINE
// ─────────────────────────────────────────────

function generateSchedule(tasks, slots, completedIds = new Set()) {
  // Step 1: Validate
  const cycles = detectCycles(tasks);
  if (cycles.length) return { schedule: [], conflicts: ["Circular dependency detected! Fix task dependencies first."], cycles };

  // Step 2: Filter eligible tasks (not completed, dep met or can be queued)
  const now = Date.now();
  const eligible = tasks.filter((t) => {
    if (completedIds.has(t.id)) return false;
    if (new Date(t.deadline).getTime() < now) return false; // expired
    if (t.duration <= 0) return false;
    return true;
  });

  const expired = tasks.filter(
    (t) => !completedIds.has(t.id) && new Date(t.deadline).getTime() < now && t.duration > 0
  );

  // Step 3: Topological sort
  const sorted = topoSort(eligible);

  // Step 4: Priority queue — sort by score descending
  const scored = sorted
    .map((t) => ({
      ...t,
      score: scoreTask(t, null, now, completedIds),
      remainingHours: t.duration,
    }))
    .sort((a, b) => b.score - a.score);

  // Step 5: Greedy interval scheduling into slots
  const schedule = []; // { taskId, slotId, date, startHour, endHour, chunkHours, label }
  const conflicts = [];
  const unscheduled = [];

  // Build a mutable slot availability map
  const slotAvail = {}; // slotId -> remainingHours per date
  const today = new Date();
  today.setHours(0, 0, 0, 0);

  // Sort slots by date and energy (high energy first for matching)
  const futureDates = Array.from({ length: 14 }, (_, i) => {
    const d = new Date(today);
    d.setDate(d.getDate() + i);
    return d;
  });

  const taskRemainder = {}; // taskId -> hours left to schedule
  scored.forEach((t) => (taskRemainder[t.id] = t.duration));

  for (const task of scored) {
    const deadline = new Date(task.deadline);
    deadline.setHours(23, 59, 59);
    let scheduled = false;

    const depsReady = (task.dependencies || []).every((d) => completedIds.has(d));

    for (const date of futureDates) {
      if (date > deadline) break;

      // Find best energy-matched slot for this date
      const daySlots = slots.filter((s) => {
        const slotDay = s.dayOfWeek; // 0-6
        return slotDay === date.getDay() && s.enabled !== false;
      });

      // Sort slots by energy match
      const sortedSlots = [...daySlots].sort((a, b) => {
        const aMatch = Math.abs(a.energy - task.cognitiveLoad);
        const bMatch = Math.abs(b.energy - task.cognitiveLoad);
        return aMatch - bMatch;
      });

      for (const slot of sortedSlots) {
        const key = `${slot.id}_${date.toDateString()}`;
        const slotDuration = slot.endHour - slot.startHour;
        if (!slotAvail[key]) slotAvail[key] = slotDuration;
        if (slotAvail[key] <= 0) continue;

        const available = slotAvail[key];
        const needed = taskRemainder[task.id];
        if (needed <= 0) break;

        const chunk = task.splittable ? Math.min(available, needed, 3) : Math.min(available, needed);

        if (!task.splittable && chunk < needed && available < needed) continue;

        const startHour = slot.startHour + (slotDuration - slotAvail[key]);
        schedule.push({
          taskId: task.id,
          taskName: task.name,
          subject: task.subject,
          slotId: slot.id,
          date: date.toDateString(),
          dateObj: new Date(date),
          startHour,
          endHour: startHour + chunk,
          chunkHours: chunk,
          energy: slot.energy,
          cogLoad: task.cognitiveLoad,
          priority: task.priority,
          color: subjectColor(task.subject),
          depsReady,
        });

        slotAvail[key] -= chunk;
        taskRemainder[task.id] -= chunk;

        if (taskRemainder[task.id] <= 0) {
          scheduled = true;
          break;
        }
      }
      if (taskRemainder[task.id] <= 0) {
        scheduled = true;
        break;
      }
    }

    if (taskRemainder[task.id] > 0) {
      if (taskRemainder[task.id] < task.duration) {
        conflicts.push(`⚠️ "${task.name}" only partially scheduled — ${taskRemainder[task.id].toFixed(1)}h unfit`);
      } else {
        unscheduled.push(task.name);
        conflicts.push(`❌ "${task.name}" could not be scheduled — no free slots before deadline`);
      }
    }
  }

  // Stress indicators per date
  const stressMap = {};
  schedule.forEach((s) => {
    stressMap[s.date] = (stressMap[s.date] || 0) + s.chunkHours * s.cogLoad;
  });

  return { schedule, conflicts, cycles: [], stressMap, unscheduled, expired };
}

// ─────────────────────────────────────────────
// SECTION 5: HELPERS
// ─────────────────────────────────────────────

let _colorIdx = 0;
const COLOR_PALETTE = [
  "#6EE7B7", "#93C5FD", "#FCA5A5", "#FCD34D", "#C4B5FD",
  "#F9A8D4", "#86EFAC", "#67E8F9", "#FBD38D", "#A5B4FC",
];
const subjectColorMap = {};
function subjectColor(subject) {
  if (!subjectColorMap[subject]) {
    subjectColorMap[subject] = COLOR_PALETTE[_colorIdx++ % COLOR_PALETTE.length];
  }
  return subjectColorMap[subject];
}

function fmtHour(h) {
  const hr = Math.floor(h);
  const min = Math.round((h - hr) * 60);
  const ampm = hr >= 12 ? "PM" : "AM";
  const displayHr = hr % 12 || 12;
  return `${displayHr}:${min.toString().padStart(2, "0")} ${ampm}`;
}

function uid() {
  return Math.random().toString(36).slice(2, 9);
}

const DAY_NAMES = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];
const DAY_NAMES_FULL = ["Sunday","Monday","Tuesday","Wednesday","Thursday","Friday","Saturday"];

// ─────────────────────────────────────────────
// SECTION 6: SAMPLE DATA
// ─────────────────────────────────────────────

function getSampleData() {
  const now = new Date();
  const d = (days) => {
    const x = new Date(now);
    x.setDate(x.getDate() + days);
    x.setHours(23, 59, 0, 0);
    return x.toISOString().slice(0, 16);
  };

  const tasks = [
    { id: "t1", name: "OS Assignment 2", subject: "Operating Systems", deadline: d(2), duration: 4, priority: PRIORITY.HIGH, cognitiveLoad: COGLOAD.HIGH, splittable: true, dependencies: [], completed: false },
    { id: "t2", name: "DSA Lab Report", subject: "Data Structures", deadline: d(1), duration: 2, priority: PRIORITY.CRITICAL, cognitiveLoad: COGLOAD.MEDIUM, splittable: false, dependencies: [], completed: false },
    { id: "t3", name: "QM Problem Set 5", subject: "Quantum Mechanics", deadline: d(4), duration: 5, priority: PRIORITY.HIGH, cognitiveLoad: COGLOAD.HIGH, splittable: true, dependencies: ["t1"], completed: false },
    { id: "t4", name: "DM Tutorial Sheet", subject: "Discrete Maths", deadline: d(3), duration: 3, priority: PRIORITY.MEDIUM, cognitiveLoad: COGLOAD.MEDIUM, splittable: true, dependencies: [], completed: false },
    { id: "t5", name: "TechComm SOP Draft", subject: "English", deadline: d(5), duration: 2, priority: PRIORITY.LOW, cognitiveLoad: COGLOAD.LOW, splittable: true, dependencies: [], completed: false },
    { id: "t6", name: "C++ Pointers Lab", subject: "C++", deadline: d(2), duration: 3, priority: PRIORITY.HIGH, cognitiveLoad: COGLOAD.HIGH, splittable: false, dependencies: ["t2"], completed: false },
    { id: "t7", name: "India Studies MCQ Prep", subject: "India Studies", deadline: d(6), duration: 2, priority: PRIORITY.LOW, cognitiveLoad: COGLOAD.LOW, splittable: true, dependencies: [], completed: false },
  ];

  const slots = [
    { id: "s1", label: "Morning Focus", dayOfWeek: 1, startHour: 7, endHour: 10, energy: ENERGY.HIGH, enabled: true },
    { id: "s2", label: "Afternoon Block", dayOfWeek: 1, startHour: 14, endHour: 17, energy: ENERGY.MEDIUM, enabled: true },
    { id: "s3", label: "Morning Focus", dayOfWeek: 2, startHour: 7, endHour: 10, energy: ENERGY.HIGH, enabled: true },
    { id: "s4", label: "Evening Wind-down", dayOfWeek: 2, startHour: 19, endHour: 21, energy: ENERGY.LOW, enabled: true },
    { id: "s5", label: "Morning Focus", dayOfWeek: 3, startHour: 8, endHour: 11, energy: ENERGY.HIGH, enabled: true },
    { id: "s6", label: "Afternoon Block", dayOfWeek: 3, startHour: 15, endHour: 18, energy: ENERGY.MEDIUM, enabled: true },
    { id: "s7", label: "Morning Focus", dayOfWeek: 4, startHour: 7, endHour: 10, energy: ENERGY.HIGH, enabled: true },
    { id: "s8", label: "Morning Focus", dayOfWeek: 5, startHour: 9, endHour: 12, energy: ENERGY.MEDIUM, enabled: true },
    { id: "s9", label: "Weekend Deep Work", dayOfWeek: 6, startHour: 9, endHour: 13, energy: ENERGY.HIGH, enabled: true },
    { id: "s10", label: "Weekend Review", dayOfWeek: 0, startHour: 10, endHour: 13, energy: ENERGY.MEDIUM, enabled: true },
  ];

  return { tasks, slots };
}

// ─────────────────────────────────────────────
// SECTION 7: UI COMPONENTS
// ─────────────────────────────────────────────

const FONTS = `@import url('https://fonts.googleapis.com/css2?family=Syne:wght@400;600;700;800&family=JetBrains+Mono:wght@400;500&family=Instrument+Sans:wght@400;500;600&display=swap');`;

const globalStyle = `
  ${FONTS}
  *, *::before, *::after { box-sizing: border-box; margin: 0; padding: 0; }
  :root {
    --bg: #0A0B0F;
    --surface: #111318;
    --surface2: #181C24;
    --border: #1E2535;
    --accent: #00FFB2;
    --accent2: #7B61FF;
    --accent3: #FF6B6B;
    --text: #E8EAF0;
    --muted: #6B7280;
    --warn: #F59E0B;
    --error: #EF4444;
    --success: #10B981;
    --font-display: 'Syne', sans-serif;
    --font-body: 'Instrument Sans', sans-serif;
    --font-mono: 'JetBrains Mono', monospace;
  }
  body { background: var(--bg); color: var(--text); font-family: var(--font-body); }
  ::-webkit-scrollbar { width: 4px; height: 4px; }
  ::-webkit-scrollbar-track { background: var(--surface); }
  ::-webkit-scrollbar-thumb { background: var(--border); border-radius: 2px; }
  input, select, textarea {
    background: var(--surface2);
    border: 1px solid var(--border);
    color: var(--text);
    border-radius: 8px;
    padding: 8px 12px;
    font-family: var(--font-body);
    font-size: 13px;
    outline: none;
    transition: border-color 0.2s;
    width: 100%;
  }
  input:focus, select:focus, textarea:focus { border-color: var(--accent2); }
  label { font-size: 11px; color: var(--muted); text-transform: uppercase; letter-spacing: 0.08em; margin-bottom: 4px; display: block; }
  button {
    cursor: pointer;
    border: none;
    font-family: var(--font-body);
    border-radius: 8px;
    padding: 9px 18px;
    font-size: 13px;
    font-weight: 600;
    transition: all 0.15s;
  }
  @keyframes fadeIn { from { opacity: 0; transform: translateY(8px); } to { opacity: 1; transform: none; } }
  @keyframes pulse { 0%,100% { opacity:1; } 50% { opacity:0.5; } }
  .fadeIn { animation: fadeIn 0.35s ease forwards; }
`;

// ─── Badge ───
function Badge({ children, color = "var(--accent2)", small }) {
  return (
    <span style={{
      display: "inline-flex", alignItems: "center",
      background: color + "22", color, border: `1px solid ${color}44`,
      borderRadius: 6, padding: small ? "1px 7px" : "3px 10px",
      fontSize: small ? 10 : 11, fontFamily: "var(--font-mono)", fontWeight: 600,
      letterSpacing: "0.04em", whiteSpace: "nowrap",
    }}>{children}</span>
  );
}

// ─── Btn ───
function Btn({ children, onClick, variant = "primary", disabled, small, icon }) {
  const styles = {
    primary: { background: "var(--accent)", color: "#000", },
    secondary: { background: "var(--surface2)", color: "var(--text)", border: "1px solid var(--border)" },
    danger: { background: "var(--error) + '22'", color: "var(--error)", border: "1px solid var(--error)44" },
    ghost: { background: "transparent", color: "var(--muted)", border: "1px solid transparent" },
    purple: { background: "var(--accent2)", color: "#fff" },
  };
  return (
    <button
      onClick={onClick}
      disabled={disabled}
      style={{
        ...styles[variant],
        padding: small ? "5px 12px" : "9px 18px",
        fontSize: small ? 12 : 13,
        opacity: disabled ? 0.5 : 1,
        display: "inline-flex", alignItems: "center", gap: 6,
      }}
    >
      {icon && <span>{icon}</span>}
      {children}
    </button>
  );
}

// ─── Section card ───
function Card({ children, style, className }) {
  return (
    <div className={className} style={{
      background: "var(--surface)",
      border: "1px solid var(--border)",
      borderRadius: 16,
      padding: 20,
      ...style
    }}>{children}</div>
  );
}

// ─── Progress bar ───
function ProgressBar({ value, max, color = "var(--accent)" }) {
  const pct = Math.min(100, Math.round((value / max) * 100));
  return (
    <div style={{ background: "var(--surface2)", borderRadius: 4, height: 6, overflow: "hidden" }}>
      <div style={{ width: `${pct}%`, height: "100%", background: color, borderRadius: 4, transition: "width 0.4s" }} />
    </div>
  );
}

// ─────────────────────────────────────────────
// SECTION 8: MAIN APP
// ─────────────────────────────────────────────

export default function App() {
  const { tasks: sampleTasks, slots: sampleSlots } = getSampleData();
  const [tasks, setTasks] = useState(sampleTasks);
  const [slots, setSlots] = useState(sampleSlots);
  const [completed, setCompleted] = useState(new Set());
  const [view, setView] = useState("dashboard"); // dashboard | tasks | slots | schedule | graph | algo
  const [scheduleResult, setScheduleResult] = useState(null);
  const [showTaskForm, setShowTaskForm] = useState(false);
  const [showSlotForm, setShowSlotForm] = useState(false);
  const [editTask, setEditTask] = useState(null);
  const [notification, setNotification] = useState(null);
  const [scheduleView, setScheduleView] = useState("timeline"); // timeline | list

  const notify = useCallback((msg, type = "success") => {
    setNotification({ msg, type });
    setTimeout(() => setNotification(null), 3000);
  }, []);

  const runSchedule = useCallback(() => {
    const result = generateSchedule(tasks, slots, completed);
    setScheduleResult(result);
    notify(`Schedule computed — ${result.schedule.length} sessions planned`);
  }, [tasks, slots, completed]);

  // Auto-run on mount
  useEffect(() => { runSchedule(); }, []);

  const completeTask = (taskId) => {
    const next = new Set(completed);
    next.add(taskId);
    setCompleted(next);
    notify(`Task marked complete ✓`, "success");
    setTimeout(() => {
      const result = generateSchedule(tasks, slots, next);
      setScheduleResult(result);
    }, 100);
  };

  const deleteTask = (taskId) => {
    setTasks((prev) => prev.filter((t) => t.id !== taskId));
    notify("Task removed", "warn");
  };

  const saveTask = (task) => {
    if (editTask) {
      setTasks((prev) => prev.map((t) => (t.id === task.id ? task : t)));
      setEditTask(null);
      notify("Task updated");
    } else {
      setTasks((prev) => [...prev, { ...task, id: uid(), completed: false }]);
      notify("Task added ✓");
    }
    setShowTaskForm(false);
    setTimeout(runSchedule, 50);
  };

  const saveSlot = (slot) => {
    setSlots((prev) => [...prev, { ...slot, id: uid() }]);
    setShowSlotForm(false);
    notify("Time slot added");
    setTimeout(runSchedule, 50);
  };

  const deleteSlot = (slotId) => {
    setSlots((prev) => prev.filter((s) => s.id !== slotId));
    setTimeout(runSchedule, 50);
  };

  const activeTasks = tasks.filter((t) => !completed.has(t.id));
  const now = Date.now();
  const urgentCount = activeTasks.filter((t) => {
    const h = (new Date(t.deadline) - now) / 3600000;
    return h < 24 && h > 0;
  }).length;
  const overloadDays = scheduleResult
    ? Object.entries(scheduleResult.stressMap || {}).filter(([, v]) => v > 12).length
    : 0;

  const cycles = detectCycles(tasks);

  return (
    <>
      <style>{globalStyle}</style>
      <div style={{ minHeight: "100vh", background: "var(--bg)", display: "flex", flexDirection: "column" }}>
        {/* ─── Notification ─── */}
        {notification && (
          <div className="fadeIn" style={{
            position: "fixed", top: 20, right: 20, zIndex: 9999,
            background: notification.type === "success" ? "var(--success)" : notification.type === "warn" ? "var(--warn)" : "var(--error)",
            color: "#000", padding: "10px 20px", borderRadius: 10,
            fontWeight: 600, fontSize: 13, boxShadow: "0 4px 24px #0008",
          }}>{notification.msg}</div>
        )}

        {/* ─── Header ─── */}
        <header style={{
          borderBottom: "1px solid var(--border)",
          padding: "0 32px",
          display: "flex", alignItems: "center", gap: 24,
          height: 60, background: "var(--surface)", position: "sticky", top: 0, zIndex: 100,
        }}>
          <div style={{ fontFamily: "var(--font-display)", fontWeight: 800, fontSize: 20, color: "var(--accent)", letterSpacing: "-0.02em" }}>
            NEXUS
          </div>
          <div style={{ width: 1, height: 28, background: "var(--border)" }} />
          <nav style={{ display: "flex", gap: 4 }}>
            {[
              { id: "dashboard", label: "Dashboard", icon: "◈" },
              { id: "tasks", label: "Tasks", icon: "◎" },
              { id: "slots", label: "Time Slots", icon: "⌖" },
              { id: "schedule", label: "Schedule", icon: "▦" },
              { id: "graph", label: "Dependency Graph", icon: "⌘" },
              { id: "algo", label: "Algorithm", icon: "∑" },
            ].map((v) => (
              <button key={v.id} onClick={() => setView(v.id)} style={{
                background: view === v.id ? "var(--accent2)22" : "transparent",
                color: view === v.id ? "var(--accent2)" : "var(--muted)",
                border: view === v.id ? "1px solid var(--accent2)44" : "1px solid transparent",
                borderRadius: 8, padding: "5px 14px", fontSize: 12, fontWeight: 600, cursor: "pointer",
                display: "flex", alignItems: "center", gap: 6,
              }}>
                <span style={{ fontSize: 14 }}>{v.icon}</span>
                <span>{v.label}</span>
              </button>
            ))}
          </nav>
          <div style={{ marginLeft: "auto", display: "flex", gap: 10, alignItems: "center" }}>
            {cycles.length > 0 && <Badge color="var(--error)">⚠ Cycle Detected</Badge>}
            {urgentCount > 0 && <Badge color="var(--warn)">{urgentCount} Urgent</Badge>}
            <Btn onClick={runSchedule} variant="primary" icon="↻">Recompute</Btn>
          </div>
        </header>

        {/* ─── Content ─── */}
        <main style={{ flex: 1, padding: "28px 32px", maxWidth: 1400, margin: "0 auto", width: "100%" }}>
          {view === "dashboard" && <Dashboard tasks={tasks} slots={slots} scheduleResult={scheduleResult} completed={completed} onRecompute={runSchedule} />}
          {view === "tasks" && (
            <TasksView tasks={tasks} completed={completed} onComplete={completeTask} onDelete={deleteTask} onEdit={(t) => { setEditTask(t); setShowTaskForm(true); }} onAdd={() => { setEditTask(null); setShowTaskForm(true); }} scheduleResult={scheduleResult} />
          )}
          {view === "slots" && <SlotsView slots={slots} onAdd={() => setShowSlotForm(true)} onDelete={deleteSlot} onToggle={(id) => { setSlots((prev) => prev.map((s) => s.id === id ? { ...s, enabled: !s.enabled } : s)); setTimeout(runSchedule, 50); }} />}
          {view === "schedule" && <ScheduleView scheduleResult={scheduleResult} tasks={tasks} slots={slots} viewMode={scheduleView} setViewMode={setScheduleView} />}
          {view === "graph" && <GraphView tasks={tasks} completed={completed} />}
          {view === "algo" && <AlgorithmView tasks={tasks} scheduleResult={scheduleResult} />}
        </main>
      </div>

      {showTaskForm && <TaskForm initial={editTask} tasks={tasks} onSave={saveTask} onClose={() => { setShowTaskForm(false); setEditTask(null); }} />}
      {showSlotForm && <SlotForm onSave={saveSlot} onClose={() => setShowSlotForm(false)} />}
    </>
  );
}

// ─────────────────────────────────────────────
// DASHBOARD VIEW
// ─────────────────────────────────────────────

function Dashboard({ tasks, slots, scheduleResult, completed, onRecompute }) {
  const now = Date.now();
  const active = tasks.filter((t) => !completed.has(t.id) && new Date(t.deadline) > now);
  const expired = tasks.filter((t) => !completed.has(t.id) && new Date(t.deadline) <= now);
  const totalHours = active.reduce((a, t) => a + t.duration, 0);
  const scheduledSessions = scheduleResult?.schedule?.length || 0;
  const conflicts = scheduleResult?.conflicts || [];
  const stressMap = scheduleResult?.stressMap || {};

  const today = new Date().toDateString();
  const todaySessions = (scheduleResult?.schedule || []).filter((s) => s.date === today);
  const todayHours = todaySessions.reduce((a, s) => a + s.chunkHours, 0);

  const completionRate = tasks.length ? Math.round((completed.size / tasks.length) * 100) : 0;

  return (
    <div className="fadeIn">
      <div style={{ marginBottom: 28 }}>
        <h1 style={{ fontFamily: "var(--font-display)", fontSize: 32, fontWeight: 800, letterSpacing: "-0.03em", color: "var(--text)" }}>
          Workload Dashboard
        </h1>
        <p style={{ color: "var(--muted)", fontSize: 14, marginTop: 4 }}>
          Your intelligent academic load balancer — powered by DAG scheduling + energy-matching
        </p>
      </div>

      {/* Stats row */}
      <div style={{ display: "grid", gridTemplateColumns: "repeat(5, 1fr)", gap: 16, marginBottom: 24 }}>
        {[
          { label: "Active Tasks", value: active.length, accent: "var(--accent)", icon: "◎" },
          { label: "Total Hours Left", value: `${totalHours}h`, accent: "var(--accent2)", icon: "⏳" },
          { label: "Sessions Planned", value: scheduledSessions, accent: "#67E8F9", icon: "▦" },
          { label: "Today's Load", value: `${todayHours}h`, accent: "var(--warn)", icon: "☀" },
          { label: "Completion", value: `${completionRate}%`, accent: "var(--success)", icon: "✓" },
        ].map((s) => (
          <Card key={s.label}>
            <div style={{ fontSize: 22, marginBottom: 6 }}>{s.icon}</div>
            <div style={{ fontFamily: "var(--font-display)", fontSize: 26, fontWeight: 800, color: s.accent }}>{s.value}</div>
            <div style={{ color: "var(--muted)", fontSize: 12, marginTop: 4 }}>{s.label}</div>
          </Card>
        ))}
      </div>

      <div style={{ display: "grid", gridTemplateColumns: "2fr 1fr", gap: 20, marginBottom: 20 }}>
        {/* Today's plan */}
        <Card>
          <h3 style={{ fontFamily: "var(--font-display)", fontWeight: 700, fontSize: 16, marginBottom: 16 }}>
            Today's Schedule
          </h3>
          {todaySessions.length === 0 ? (
            <div style={{ color: "var(--muted)", fontSize: 13, padding: "20px 0", textAlign: "center" }}>
              No sessions planned for today 🎉
            </div>
          ) : (
            <div style={{ display: "flex", flexDirection: "column", gap: 10 }}>
              {todaySessions.map((s, i) => (
                <div key={i} style={{
                  display: "flex", alignItems: "center", gap: 12,
                  background: "var(--surface2)", borderRadius: 10, padding: "10px 14px",
                  borderLeft: `3px solid ${s.color}`,
                }}>
                  <div style={{ fontFamily: "var(--font-mono)", fontSize: 11, color: "var(--muted)", minWidth: 90 }}>
                    {fmtHour(s.startHour)} – {fmtHour(s.endHour)}
                  </div>
                  <div style={{ flex: 1 }}>
                    <div style={{ fontSize: 13, fontWeight: 600 }}>{s.taskName}</div>
                    <div style={{ fontSize: 11, color: "var(--muted)" }}>{s.subject}</div>
                  </div>
                  <Badge color={s.color} small>{s.chunkHours}h</Badge>
                  <Badge color={ENERGY_COLORS[s.energy]} small>{ENERGY_LABELS[s.energy]}</Badge>
                </div>
              ))}
            </div>
          )}
        </Card>

        {/* Conflicts */}
        <Card>
          <h3 style={{ fontFamily: "var(--font-display)", fontWeight: 700, fontSize: 16, marginBottom: 16 }}>
            Conflicts & Alerts
          </h3>
          {conflicts.length === 0 && expired.length === 0 ? (
            <div style={{ color: "var(--success)", fontSize: 13, textAlign: "center", padding: "20px 0" }}>
              All tasks scheduled cleanly ✓
            </div>
          ) : (
            <div style={{ display: "flex", flexDirection: "column", gap: 8 }}>
              {expired.map((t) => (
                <div key={t.id} style={{ background: "var(--error)11", border: "1px solid var(--error)33", borderRadius: 8, padding: "8px 12px", fontSize: 12, color: "var(--error)" }}>
                  ⏰ EXPIRED: "{t.name}"
                </div>
              ))}
              {conflicts.map((c, i) => (
                <div key={i} style={{
                  background: c.startsWith("❌") ? "var(--error)11" : "var(--warn)11",
                  border: `1px solid ${c.startsWith("❌") ? "var(--error)" : "var(--warn)"}33`,
                  borderRadius: 8, padding: "8px 12px", fontSize: 12,
                  color: c.startsWith("❌") ? "var(--error)" : "var(--warn)",
                }}>
                  {c}
                </div>
              ))}
            </div>
          )}
        </Card>
      </div>

      {/* Weekly stress heatmap */}
      <Card>
        <h3 style={{ fontFamily: "var(--font-display)", fontWeight: 700, fontSize: 16, marginBottom: 16 }}>
          7-Day Stress Forecast
        </h3>
        <div style={{ display: "grid", gridTemplateColumns: "repeat(7, 1fr)", gap: 10 }}>
          {Array.from({ length: 7 }, (_, i) => {
            const d = new Date();
            d.setDate(d.getDate() + i);
            const ds = d.toDateString();
            const stress = stressMap[ds] || 0;
            const level = stress === 0 ? 0 : stress < 6 ? 1 : stress < 12 ? 2 : 3;
            const colors = ["var(--surface2)", "var(--success)", "var(--warn)", "var(--error)"];
            const labels = ["Free", "Light", "Moderate", "Heavy"];
            return (
              <div key={i} style={{ textAlign: "center" }}>
                <div style={{ fontSize: 11, color: "var(--muted)", marginBottom: 8 }}>{i === 0 ? "Today" : DAY_NAMES[d.getDay()]}</div>
                <div style={{
                  height: 60, borderRadius: 10, background: colors[level],
                  opacity: level === 0 ? 0.3 : 0.8, marginBottom: 6,
                  display: "flex", alignItems: "center", justifyContent: "center",
                  fontSize: 18,
                }}>
                  {level === 0 ? "—" : level === 1 ? "😌" : level === 2 ? "😤" : "🔥"}
                </div>
                <div style={{ fontSize: 10, color: colors[level], fontWeight: 600 }}>{labels[level]}</div>
                {stress > 0 && <div style={{ fontSize: 10, color: "var(--muted)", fontFamily: "var(--font-mono)" }}>{stress.toFixed(1)}pt</div>}
              </div>
            );
          })}
        </div>
      </Card>
    </div>
  );
}

// ─────────────────────────────────────────────
// TASKS VIEW
// ─────────────────────────────────────────────

const ENERGY_COLORS = { 1: "#F59E0B", 2: "#67E8F9", 3: "#6EE7B7" };
const PRIORITY_COLORS = { 1: "var(--muted)", 2: "#67E8F9", 3: "var(--accent2)", 4: "var(--error)" };

function TasksView({ tasks, completed, onComplete, onDelete, onEdit, onAdd, scheduleResult }) {
  const now = Date.now();
  const [filter, setFilter] = useState("all");

  const filtered = tasks.filter((t) => {
    if (filter === "active") return !completed.has(t.id);
    if (filter === "done") return completed.has(t.id);
    if (filter === "urgent") return !completed.has(t.id) && (new Date(t.deadline) - now) / 3600000 < 24;
    return true;
  });

  return (
    <div className="fadeIn">
      <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 24 }}>
        <div>
          <h1 style={{ fontFamily: "var(--font-display)", fontSize: 28, fontWeight: 800, letterSpacing: "-0.03em" }}>Tasks</h1>
          <p style={{ color: "var(--muted)", fontSize: 13 }}>{tasks.length} total · {completed.size} completed</p>
        </div>
        <div style={{ display: "flex", gap: 10 }}>
          <div style={{ display: "flex", gap: 4, background: "var(--surface)", border: "1px solid var(--border)", borderRadius: 10, padding: 4 }}>
            {["all", "active", "urgent", "done"].map((f) => (
              <button key={f} onClick={() => setFilter(f)} style={{
                background: filter === f ? "var(--accent2)" : "transparent",
                color: filter === f ? "#fff" : "var(--muted)",
                border: "none", borderRadius: 7, padding: "5px 14px", fontSize: 12, fontWeight: 600, cursor: "pointer", textTransform: "capitalize",
              }}>{f}</button>
            ))}
          </div>
          <Btn onClick={onAdd} variant="primary" icon="+">Add Task</Btn>
        </div>
      </div>

      <div style={{ display: "flex", flexDirection: "column", gap: 10 }}>
        {filtered.map((task) => {
          const hoursLeft = (new Date(task.deadline) - now) / 3600000;
          const isExpired = hoursLeft < 0;
          const isUrgent = hoursLeft < 24 && hoursLeft > 0;
          const isDone = completed.has(task.id);
          const sessions = scheduleResult?.schedule?.filter((s) => s.taskId === task.id) || [];

          return (
            <Card key={task.id} className="fadeIn" style={{ opacity: isDone ? 0.5 : 1 }}>
              <div style={{ display: "flex", alignItems: "flex-start", gap: 16 }}>
                <div style={{ display: "flex", flexDirection: "column", gap: 6, flex: 1 }}>
                  <div style={{ display: "flex", alignItems: "center", gap: 10, flexWrap: "wrap" }}>
                    <div style={{
                      fontFamily: "var(--font-display)", fontWeight: 700, fontSize: 15,
                      textDecoration: isDone ? "line-through" : "none", color: isDone ? "var(--muted)" : "var(--text)",
                    }}>{task.name}</div>
                    <Badge color={PRIORITY_COLORS[task.priority]} small>{PRIORITY_LABELS[task.priority]}</Badge>
                    <Badge color={subjectColor(task.subject)} small>{task.subject}</Badge>
                    {isExpired && <Badge color="var(--error)" small>EXPIRED</Badge>}
                    {isUrgent && <Badge color="var(--warn)" small>URGENT</Badge>}
                    {task.splittable && <Badge color="var(--muted)" small>Splittable</Badge>}
                  </div>
                  <div style={{ display: "flex", gap: 20, fontSize: 12, color: "var(--muted)" }}>
                    <span>⏱ {task.duration}h estimated</span>
                    <span>📅 Deadline: {new Date(task.deadline).toLocaleDateString()} {new Date(task.deadline).toLocaleTimeString([], { hour: "2-digit", minute: "2-digit" })}</span>
                    <span>🧠 {COGLOAD_LABELS[task.cognitiveLoad]} cognitive load</span>
                    {task.dependencies?.length > 0 && <span>🔗 {task.dependencies.length} dep(s)</span>}
                  </div>
                  {sessions.length > 0 && (
                    <div style={{ display: "flex", gap: 6, flexWrap: "wrap", marginTop: 4 }}>
                      {sessions.map((s, i) => (
                        <div key={i} style={{
                          background: s.color + "22", border: `1px solid ${s.color}44`,
                          color: s.color, borderRadius: 6, padding: "2px 8px",
                          fontSize: 10, fontFamily: "var(--font-mono)",
                        }}>
                          {s.date.slice(0, 3)} {fmtHour(s.startHour)}–{fmtHour(s.endHour)}
                        </div>
                      ))}
                    </div>
                  )}
                  <div style={{ marginTop: 6 }}>
                    <ProgressBar value={sessions.reduce((a, s) => a + s.chunkHours, 0)} max={task.duration} color={subjectColor(task.subject)} />
                  </div>
                </div>
                <div style={{ display: "flex", gap: 8, flexShrink: 0 }}>
                  {!isDone && <Btn onClick={() => onComplete(task.id)} variant="secondary" small icon="✓">Done</Btn>}
                  <Btn onClick={() => onEdit(task)} variant="ghost" small icon="✎">Edit</Btn>
                  <Btn onClick={() => onDelete(task.id)} variant="ghost" small icon="✕"></Btn>
                </div>
              </div>
            </Card>
          );
        })}
        {filtered.length === 0 && (
          <div style={{ textAlign: "center", color: "var(--muted)", padding: "60px 0", fontSize: 14 }}>
            No tasks here. Add one!
          </div>
        )}
      </div>
    </div>
  );
}

// ─────────────────────────────────────────────
// SLOTS VIEW
// ─────────────────────────────────────────────

function SlotsView({ slots, onAdd, onDelete, onToggle }) {
  const byDay = {};
  slots.forEach((s) => {
    if (!byDay[s.dayOfWeek]) byDay[s.dayOfWeek] = [];
    byDay[s.dayOfWeek].push(s);
  });

  return (
    <div className="fadeIn">
      <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 24 }}>
        <div>
          <h1 style={{ fontFamily: "var(--font-display)", fontSize: 28, fontWeight: 800, letterSpacing: "-0.03em" }}>Time Slots</h1>
          <p style={{ color: "var(--muted)", fontSize: 13 }}>Define your available study windows and energy levels</p>
        </div>
        <Btn onClick={onAdd} variant="primary" icon="+">Add Slot</Btn>
      </div>

      <div style={{ display: "grid", gridTemplateColumns: "repeat(7, 1fr)", gap: 12 }}>
        {[0, 1, 2, 3, 4, 5, 6].map((day) => (
          <div key={day}>
            <div style={{ fontFamily: "var(--font-display)", fontWeight: 700, fontSize: 13, color: "var(--accent)", marginBottom: 10, textAlign: "center" }}>
              {DAY_NAMES_FULL[day]}
            </div>
            <div style={{ display: "flex", flexDirection: "column", gap: 8 }}>
              {(byDay[day] || []).map((slot) => (
                <div key={slot.id} style={{
                  background: slot.enabled !== false ? "var(--surface2)" : "var(--surface)",
                  border: `1px solid ${ENERGY_COLORS[slot.energy]}${slot.enabled !== false ? "66" : "22"}`,
                  borderRadius: 10, padding: 10, opacity: slot.enabled !== false ? 1 : 0.5,
                }}>
                  <div style={{ fontSize: 11, fontWeight: 600, color: ENERGY_COLORS[slot.energy], marginBottom: 4 }}>{ENERGY_LABELS[slot.energy]}</div>
                  <div style={{ fontSize: 10, color: "var(--muted)", fontFamily: "var(--font-mono)" }}>{fmtHour(slot.startHour)}–{fmtHour(slot.endHour)}</div>
                  <div style={{ fontSize: 10, color: "var(--muted)", marginTop: 2 }}>{slot.label}</div>
                  <div style={{ display: "flex", gap: 4, marginTop: 8 }}>
                    <button onClick={() => onToggle(slot.id)} style={{
                      background: slot.enabled !== false ? "var(--success)22" : "var(--muted)22",
                      color: slot.enabled !== false ? "var(--success)" : "var(--muted)",
                      border: "none", borderRadius: 5, padding: "2px 8px", fontSize: 10, cursor: "pointer",
                    }}>{slot.enabled !== false ? "ON" : "OFF"}</button>
                    <button onClick={() => onDelete(slot.id)} style={{
                      background: "var(--error)11", color: "var(--error)", border: "none",
                      borderRadius: 5, padding: "2px 8px", fontSize: 10, cursor: "pointer",
                    }}>✕</button>
                  </div>
                </div>
              ))}
              {!(byDay[day] || []).length && (
                <div style={{ color: "var(--muted)", fontSize: 11, textAlign: "center", padding: "12px 0", borderRadius: 10, border: "1px dashed var(--border)" }}>
                  No slots
                </div>
              )}
            </div>
          </div>
        ))}
      </div>
    </div>
  );
}

// ─────────────────────────────────────────────
// SCHEDULE VIEW
// ─────────────────────────────────────────────

function ScheduleView({ scheduleResult, tasks, slots, viewMode, setViewMode }) {
  if (!scheduleResult) return <div style={{ color: "var(--muted)", textAlign: "center", paddingTop: 80 }}>Run the scheduler first.</div>;

  const { schedule, conflicts, stressMap } = scheduleResult;

  // Group by date
  const byDate = {};
  schedule.forEach((s) => {
    if (!byDate[s.date]) byDate[s.date] = [];
    byDate[s.date].push(s);
  });

  const dates = Object.keys(byDate).sort((a, b) => new Date(a) - new Date(b));

  return (
    <div className="fadeIn">
      <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 24 }}>
        <div>
          <h1 style={{ fontFamily: "var(--font-display)", fontSize: 28, fontWeight: 800, letterSpacing: "-0.03em" }}>Optimized Schedule</h1>
          <p style={{ color: "var(--muted)", fontSize: 13 }}>{schedule.length} sessions · {dates.length} days</p>
        </div>
        <div style={{ display: "flex", gap: 8 }}>
          <div style={{ display: "flex", gap: 4, background: "var(--surface)", border: "1px solid var(--border)", borderRadius: 10, padding: 4 }}>
            {["timeline", "list"].map((m) => (
              <button key={m} onClick={() => setViewMode(m)} style={{
                background: viewMode === m ? "var(--accent2)" : "transparent",
                color: viewMode === m ? "#fff" : "var(--muted)",
                border: "none", borderRadius: 7, padding: "5px 14px", fontSize: 12, fontWeight: 600, cursor: "pointer", textTransform: "capitalize",
              }}>{m}</button>
            ))}
          </div>
        </div>
      </div>

      {conflicts.length > 0 && (
        <div style={{ marginBottom: 20, display: "flex", flexDirection: "column", gap: 8 }}>
          {conflicts.map((c, i) => (
            <div key={i} style={{
              background: c.startsWith("❌") ? "var(--error)11" : "var(--warn)11",
              border: `1px solid ${c.startsWith("❌") ? "var(--error)" : "var(--warn)"}44`,
              borderRadius: 10, padding: "10px 16px", fontSize: 13,
              color: c.startsWith("❌") ? "var(--error)" : "var(--warn)",
            }}>{c}</div>
          ))}
        </div>
      )}

      {viewMode === "timeline" && (
        <div style={{ display: "flex", flexDirection: "column", gap: 20 }}>
          {dates.map((date) => {
            const sessions = byDate[date].sort((a, b) => a.startHour - b.startHour);
            const stress = stressMap[date] || 0;
            const stressLevel = stress < 6 ? "var(--success)" : stress < 12 ? "var(--warn)" : "var(--error)";
            const d = new Date(date);
            const isToday = date === new Date().toDateString();

            return (
              <Card key={date} style={{ borderColor: isToday ? "var(--accent2)55" : "var(--border)" }}>
                <div style={{ display: "flex", justifyContent: "space-between", alignItems: "center", marginBottom: 14 }}>
                  <div>
                    <span style={{ fontFamily: "var(--font-display)", fontWeight: 700, fontSize: 16 }}>
                      {isToday ? "Today — " : ""}{DAY_NAMES_FULL[d.getDay()]}, {d.toLocaleDateString("en-US", { month: "short", day: "numeric" })}
                    </span>
                    {isToday && <Badge color="var(--accent2)" small style={{ marginLeft: 10 }}>Today</Badge>}
                  </div>
                  <div style={{ display: "flex", gap: 10, alignItems: "center" }}>
                    <div style={{ fontSize: 11, color: "var(--muted)" }}>Stress: </div>
                    <div style={{ width: 80 }}><ProgressBar value={stress} max={18} color={stressLevel} /></div>
                    <div style={{ fontSize: 11, color: stressLevel, fontFamily: "var(--font-mono)" }}>{stress.toFixed(1)}</div>
                  </div>
                </div>

                {/* Timeline bar */}
                <div style={{ position: "relative", height: 48, background: "var(--surface2)", borderRadius: 8, overflow: "hidden", marginBottom: 12 }}>
                  {sessions.map((s, i) => {
                    const dayStart = 6, dayEnd = 24, daySpan = dayEnd - dayStart;
                    const left = ((s.startHour - dayStart) / daySpan) * 100;
                    const width = (s.chunkHours / daySpan) * 100;
                    return (
                      <div key={i} title={`${s.taskName}: ${fmtHour(s.startHour)}–${fmtHour(s.endHour)}`} style={{
                        position: "absolute", top: 6, bottom: 6,
                        left: `${left}%`, width: `${Math.max(width, 1.5)}%`,
                        background: s.color, borderRadius: 4, opacity: 0.85,
                        display: "flex", alignItems: "center", justifyContent: "center",
                        overflow: "hidden",
                      }}>
                        <span style={{ fontSize: 9, color: "#000", fontWeight: 700, whiteSpace: "nowrap", padding: "0 3px", overflow: "hidden", textOverflow: "ellipsis" }}>
                          {s.taskName}
                        </span>
                      </div>
                    );
                  })}
                  {/* Hour markers */}
                  {[8, 10, 12, 14, 16, 18, 20, 22].map((h) => (
                    <div key={h} style={{
                      position: "absolute", top: 0, bottom: 0,
                      left: `${((h - 6) / 18) * 100}%`,
                      width: 1, background: "var(--border)",
                    }} />
                  ))}
                </div>

                {/* Session list */}
                <div style={{ display: "flex", flexDirection: "column", gap: 6 }}>
                  {sessions.map((s, i) => (
                    <div key={i} style={{
                      display: "flex", alignItems: "center", gap: 12,
                      borderLeft: `2px solid ${s.color}`, paddingLeft: 10, paddingRight: 4,
                    }}>
                      <div style={{ fontFamily: "var(--font-mono)", fontSize: 11, color: "var(--muted)", minWidth: 120 }}>
                        {fmtHour(s.startHour)} → {fmtHour(s.endHour)}
                      </div>
                      <div style={{ flex: 1, fontSize: 13, fontWeight: 600 }}>{s.taskName}</div>
                      <div style={{ fontSize: 11, color: "var(--muted)" }}>{s.subject}</div>
                      <Badge color={ENERGY_COLORS[s.energy]} small>{ENERGY_LABELS[s.energy]}</Badge>
                      <Badge color={s.color} small>{s.chunkHours}h</Badge>
                    </div>
                  ))}
                </div>
              </Card>
            );
          })}
        </div>
      )}

      {viewMode === "list" && (
        <div style={{ display: "flex", flexDirection: "column", gap: 8 }}>
          {schedule.sort((a, b) => new Date(a.date) - new Date(b.date) || a.startHour - b.startHour).map((s, i) => (
            <div key={i} style={{
              display: "grid", gridTemplateColumns: "140px 1fr 120px 120px 80px 60px",
              alignItems: "center", gap: 12,
              background: "var(--surface)", border: "1px solid var(--border)",
              borderLeft: `3px solid ${s.color}`,
              borderRadius: 10, padding: "10px 16px",
            }}>
              <div style={{ fontFamily: "var(--font-mono)", fontSize: 11, color: "var(--muted)" }}>
                {new Date(s.dateObj).toLocaleDateString("en-US", { weekday: "short", month: "short", day: "numeric" })}
              </div>
              <div style={{ fontWeight: 600, fontSize: 13 }}>{s.taskName}</div>
              <div style={{ fontSize: 12, color: "var(--muted)" }}>{s.subject}</div>
              <div style={{ fontFamily: "var(--font-mono)", fontSize: 11, color: "var(--muted)" }}>
                {fmtHour(s.startHour)}–{fmtHour(s.endHour)}
              </div>
              <Badge color={ENERGY_COLORS[s.energy]} small>{ENERGY_LABELS[s.energy]}</Badge>
              <Badge color={s.color} small>{s.chunkHours}h</Badge>
            </div>
          ))}
        </div>
      )}
    </div>
  );
}

// ─────────────────────────────────────────────
// DEPENDENCY GRAPH VIEW (SVG-based)
// ─────────────────────────────────────────────

function GraphView({ tasks, completed }) {
  const cycles = detectCycles(tasks);
  const cycleIds = new Set(cycles.flat());

  // Simple force-layout approximation
  const W = 700, H = 420;
  const nodeMap = {};
  const positions = {};

  const topoOrder = topoSort(tasks);
  const colMap = {};
  tasks.forEach((t) => {
    colMap[t.id] = 0;
  });
  topoOrder.forEach((t, i) => {
    const depCols = (t.dependencies || []).map((d) => colMap[d] || 0);
    colMap[t.id] = depCols.length ? Math.max(...depCols) + 1 : 0;
  });

  const maxCol = Math.max(...Object.values(colMap), 0);
  const colGroups = {};
  tasks.forEach((t) => {
    const c = colMap[t.id] || 0;
    if (!colGroups[c]) colGroups[c] = [];
    colGroups[c].push(t);
  });

  Object.entries(colGroups).forEach(([col, ts]) => {
    ts.forEach((t, i) => {
      positions[t.id] = {
        x: 80 + (Number(col) / Math.max(maxCol, 1)) * (W - 160),
        y: 60 + (i / Math.max(ts.length - 1, 1)) * (H - 120),
      };
    });
  });

  return (
    <div className="fadeIn">
      <div style={{ marginBottom: 24 }}>
        <h1 style={{ fontFamily: "var(--font-display)", fontSize: 28, fontWeight: 800, letterSpacing: "-0.03em" }}>Dependency Graph</h1>
        <p style={{ color: "var(--muted)", fontSize: 13 }}>DAG visualization — edges show task dependencies (A → B means B depends on A)</p>
      </div>

      {cycles.length > 0 && (
        <div style={{ background: "var(--error)11", border: "1px solid var(--error)44", borderRadius: 10, padding: "12px 16px", marginBottom: 16, color: "var(--error)", fontSize: 13 }}>
          ⚠️ Circular dependency detected: [{cycles.map((c) => c.join(" → ")).join("] [")}]
        </div>
      )}

      <Card>
        <svg width="100%" viewBox={`0 0 ${W} ${H}`} style={{ overflow: "visible" }}>
          <defs>
            <marker id="arrow" markerWidth="8" markerHeight="8" refX="6" refY="3" orient="auto">
              <path d="M0,0 L0,6 L8,3 z" fill="var(--accent2)" />
            </marker>
            <marker id="arrow-cycle" markerWidth="8" markerHeight="8" refX="6" refY="3" orient="auto">
              <path d="M0,0 L0,6 L8,3 z" fill="var(--error)" />
            </marker>
          </defs>

          {/* Edges */}
          {tasks.map((t) =>
            (t.dependencies || []).map((dep) => {
              const from = positions[dep];
              const to = positions[t.id];
              if (!from || !to) return null;
              const isCycle = cycleIds.has(t.id) && cycleIds.has(dep);
              // Slight curve
              const mx = (from.x + to.x) / 2;
              const my = (from.y + to.y) / 2 - 20;
              return (
                <g key={`${dep}-${t.id}`}>
                  <path
                    d={`M${from.x},${from.y} Q${mx},${my} ${to.x},${to.y}`}
                    stroke={isCycle ? "var(--error)" : "var(--accent2)"}
                    strokeWidth={1.5} fill="none" opacity={0.6}
                    markerEnd={isCycle ? "url(#arrow-cycle)" : "url(#arrow)"}
                    strokeDasharray={isCycle ? "5,3" : "none"}
                  />
                </g>
              );
            })
          )}

          {/* Nodes */}
          {tasks.map((t) => {
            const pos = positions[t.id];
            if (!pos) return null;
            const isDone = completed.has(t.id);
            const isCycleNode = cycleIds.has(t.id);
            const color = isCycleNode ? "var(--error)" : isDone ? "var(--success)" : subjectColor(t.subject);
            const urgency = computeUrgency(t, Date.now());
            const r = 26 + Math.min(urgency / 10, 10);
            return (
              <g key={t.id} transform={`translate(${pos.x},${pos.y})`}>
                <circle r={r} fill={color + "22"} stroke={color} strokeWidth={2} />
                {isDone && <circle r={r - 4} fill={color + "44"} />}
                <text textAnchor="middle" dominantBaseline="middle" fill={color} fontSize={9} fontWeight={700} fontFamily="var(--font-mono)">
                  {t.name.length > 12 ? t.name.slice(0, 11) + "…" : t.name}
                </text>
                <text textAnchor="middle" dominantBaseline="middle" y={r + 12} fill="var(--muted)" fontSize={9} fontFamily="var(--font-body)">
                  {t.duration}h · P{t.priority}
                </text>
                {isDone && (
                  <text textAnchor="middle" dominantBaseline="middle" fill={color} fontSize={14} y={-2}>✓</text>
                )}
              </g>
            );
          })}
        </svg>

        <div style={{ display: "flex", gap: 16, marginTop: 16, flexWrap: "wrap" }}>
          <div style={{ display: "flex", alignItems: "center", gap: 6, fontSize: 11, color: "var(--muted)" }}>
            <div style={{ width: 20, height: 2, background: "var(--accent2)" }} />
            Dependency edge
          </div>
          <div style={{ display: "flex", alignItems: "center", gap: 6, fontSize: 11, color: "var(--muted)" }}>
            <div style={{ width: 20, height: 2, background: "var(--error)", borderTop: "2px dashed var(--error)" }} />
            Cycle (invalid)
          </div>
          <div style={{ display: "flex", alignItems: "center", gap: 6, fontSize: 11, color: "var(--muted)" }}>
            Node size ∝ urgency
          </div>
        </div>
      </Card>

      <div style={{ marginTop: 20, display: "grid", gridTemplateColumns: "repeat(auto-fill, minmax(200px, 1fr))", gap: 10 }}>
        {tasks.map((t) => (
          <div key={t.id} style={{
            background: "var(--surface)", border: `1px solid ${subjectColor(t.subject)}44`,
            borderRadius: 10, padding: "10px 14px",
          }}>
            <div style={{ fontWeight: 600, fontSize: 13, marginBottom: 4 }}>{t.name}</div>
            <div style={{ fontSize: 11, color: "var(--muted)" }}>
              {t.dependencies?.length ? `Depends on: ${t.dependencies.join(", ")}` : "No dependencies"}
            </div>
            <div style={{ marginTop: 6 }}>
              <Badge color={subjectColor(t.subject)} small>{t.subject}</Badge>
            </div>
          </div>
        ))}
      </div>
    </div>
  );
}

// ─────────────────────────────────────────────
// ALGORITHM EXPLAINER VIEW
// ─────────────────────────────────────────────

function AlgorithmView({ tasks, scheduleResult }) {
  const now = Date.now();
  const scored = tasks.map((t) => ({
    ...t,
    urgency: computeUrgency(t, now),
    score: scoreTask(t, null, now, new Set()),
  })).sort((a, b) => b.score - a.score);

  const steps = [
    {
      title: "Step 1 — Cycle Detection (DFS on DAG)",
      color: "var(--error)",
      desc: "The dependency graph is traversed using DFS. If any back-edge is detected (i.e., a node is visited while still in the DFS call stack), a cycle is reported and scheduling halts for those tasks.",
      code: `function detectCycles(tasks) {
  // DFS with a visited set and a recursion stack
  // If we revisit a node that's on the stack → cycle
  visited[node] = true;
  inStack[node] = true;
  for each dep of graph[node]:
    if dep is in inStack → CYCLE FOUND
  inStack[node] = false; // backtrack
}`,
    },
    {
      title: "Step 2 — Topological Sort (Kahn's Algorithm)",
      color: "var(--accent2)",
      desc: "Tasks are ordered so that all dependencies of a task come before it in the schedule. We compute in-degrees and process zero-in-degree nodes first via BFS queue.",
      code: `// Kahn's Algorithm (BFS-based topo sort)
queue = all tasks with in-degree 0
while queue not empty:
  node = dequeue
  order.push(node)
  for each successor of node:
    in-degree[successor]--
    if in-degree[successor] == 0:
      enqueue(successor)`,
    },
    {
      title: "Step 3 — Scoring Function (Priority Queue)",
      color: "var(--accent)",
      desc: "Each task receives a composite score combining deadline urgency (log-decay), priority weight, dependency readiness, and cognitive-energy match. Tasks are sorted by this score into a max-heap order.",
      code: `score(task, slot) =
  urgency(deadline)        // 0-100, decays with log(hoursLeft)
  + priority × 25          // 25-100
  + depReady ? +20 : -50   // penalize blocked tasks
  + energyMatch(task, slot)// ±30 based on cogLoad vs slot.energy
  + splittable ? +5 : 0    // bonus for flexibility`,
    },
    {
      title: "Step 4 — Greedy Interval Scheduling",
      color: "#67E8F9",
      desc: "For each task (in score order), we scan future dates up to the deadline and greedily allocate the best energy-matched time slot. Energy matching is done by minimizing |cognitiveLoad - slotEnergy|.",
      code: `for each task (sorted by score desc):
  for each date up to deadline:
    slots = get_slots(day=date.weekday())
    sort slots by |cogLoad - slot.energy| asc
    for each slot:
      chunk = min(slot.remaining, task.remaining)
      if not splittable and chunk < task.duration: skip
      assign chunk → schedule
      break if task fully placed`,
    },
    {
      title: "Step 5 — Task Splitting (Dynamic Chunking)",
      color: "#FCA5A5",
      desc: "If a task is marked splittable, it can be distributed across multiple sessions and days. Each chunk is capped at 3h to reduce cognitive fatigue. The scheduler continues placing chunks until the task's total duration is filled.",
      code: `if task.splittable:
  chunk = min(slot.available, task.remaining, 3h)
  // Caps each chunk at 3h to avoid burnout
  // Places across multiple days if needed
else:
  chunk = min(slot.available, task.remaining)
  // Must fit in a single slot, or skip slot`,
    },
    {
      title: "Step 6 — Conflict Resolution",
      color: "var(--warn)",
      desc: "If a task cannot be fully scheduled before its deadline, it's flagged. Partial schedules are reported as warnings; completely unschedulable tasks appear as errors. The scheduler suggests splitting or deadline adjustments.",
      code: `if taskRemainder[task.id] > 0 after all dates:
  if some hours were placed:
    → WARNING: "Partially scheduled"
  else:
    → ERROR: "Cannot be scheduled"
  // User should: split task, extend deadline,
  //              add more time slots, or reprioritize`,
    },
  ];

  return (
    <div className="fadeIn">
      <div style={{ marginBottom: 24 }}>
        <h1 style={{ fontFamily: "var(--font-display)", fontSize: 28, fontWeight: 800, letterSpacing: "-0.03em" }}>Algorithm Explainer</h1>
        <p style={{ color: "var(--muted)", fontSize: 13 }}>How NEXUS computes your optimal schedule — step by step</p>
      </div>

      <div style={{ display: "flex", flexDirection: "column", gap: 16, marginBottom: 28 }}>
        {steps.map((step, i) => (
          <Card key={i} style={{ borderLeft: `3px solid ${step.color}` }}>
            <div style={{ display: "flex", gap: 16 }}>
              <div style={{
                width: 36, height: 36, borderRadius: "50%",
                background: step.color + "22", border: `1px solid ${step.color}44`,
                display: "flex", alignItems: "center", justifyContent: "center",
                fontFamily: "var(--font-mono)", fontWeight: 700, color: step.color, fontSize: 13,
                flexShrink: 0,
              }}>{i + 1}</div>
              <div style={{ flex: 1 }}>
                <div style={{ fontFamily: "var(--font-display)", fontWeight: 700, fontSize: 15, color: step.color, marginBottom: 8 }}>{step.title}</div>
                <div style={{ fontSize: 13, color: "var(--muted)", lineHeight: 1.7, marginBottom: 12 }}>{step.desc}</div>
                <pre style={{
                  background: "var(--bg)", border: "1px solid var(--border)", borderRadius: 8,
                  padding: 14, fontSize: 11, fontFamily: "var(--font-mono)", color: "#A5B4FC",
                  overflowX: "auto", lineHeight: 1.8,
                }}>{step.code}</pre>
              </div>
            </div>
          </Card>
        ))}
      </div>

      {/* Live task scoring */}
      <Card>
        <h3 style={{ fontFamily: "var(--font-display)", fontWeight: 700, fontSize: 16, marginBottom: 16 }}>Live Task Scoring</h3>
        <div style={{ overflowX: "auto" }}>
          <table style={{ width: "100%", borderCollapse: "collapse", fontSize: 12 }}>
            <thead>
              <tr style={{ color: "var(--muted)", textAlign: "left" }}>
                {["Task", "Subject", "Deadline", "Urgency", "Priority", "Dep?", "Score"].map((h) => (
                  <th key={h} style={{ padding: "6px 12px", borderBottom: "1px solid var(--border)", fontFamily: "var(--font-mono)", fontWeight: 600, fontSize: 10, letterSpacing: "0.05em" }}>{h}</th>
                ))}
              </tr>
            </thead>
            <tbody>
              {scored.map((t, i) => (
                <tr key={t.id} style={{ borderBottom: "1px solid var(--border)44" }}>
                  <td style={{ padding: "8px 12px", fontWeight: 600 }}>{t.name}</td>
                  <td style={{ padding: "8px 12px" }}><Badge color={subjectColor(t.subject)} small>{t.subject}</Badge></td>
                  <td style={{ padding: "8px 12px", fontFamily: "var(--font-mono)", fontSize: 11, color: "var(--muted)" }}>
                    {new Date(t.deadline).toLocaleDateString()}
                  </td>
                  <td style={{ padding: "8px 12px" }}>
                    <div style={{ display: "flex", alignItems: "center", gap: 8 }}>
                      <div style={{ width: 60 }}><ProgressBar value={t.urgency} max={100} color={t.urgency > 70 ? "var(--error)" : t.urgency > 40 ? "var(--warn)" : "var(--success)"} /></div>
                      <span style={{ fontFamily: "var(--font-mono)", fontSize: 10, color: "var(--muted)" }}>{t.urgency.toFixed(0)}</span>
                    </div>
                  </td>
                  <td style={{ padding: "8px 12px" }}><Badge color={PRIORITY_COLORS[t.priority]} small>{PRIORITY_LABELS[t.priority]}</Badge></td>
                  <td style={{ padding: "8px 12px", color: (t.dependencies?.length || 0) > 0 ? "var(--warn)" : "var(--success)", fontFamily: "var(--font-mono)", fontSize: 11 }}>
                    {(t.dependencies?.length || 0) > 0 ? "⚠ blocked" : "✓ ready"}
                  </td>
                  <td style={{ padding: "8px 12px" }}>
                    <div style={{ display: "flex", alignItems: "center", gap: 8 }}>
                      <div style={{ width: 80 }}><ProgressBar value={Math.max(t.score, 0)} max={200} color="var(--accent2)" /></div>
                      <span style={{ fontFamily: "var(--font-mono)", fontSize: 11, color: "var(--accent2)", fontWeight: 700 }}>{t.score.toFixed(0)}</span>
                    </div>
                  </td>
                </tr>
              ))}
            </tbody>
          </table>
        </div>
      </Card>
    </div>
  );
}

// ─────────────────────────────────────────────
// TASK FORM MODAL
// ─────────────────────────────────────────────

function TaskForm({ initial, tasks, onSave, onClose }) {
  const now = new Date();
  now.setDate(now.getDate() + 2);
  const def = {
    name: "", subject: "", deadline: now.toISOString().slice(0, 16),
    duration: 2, priority: PRIORITY.MEDIUM, cognitiveLoad: COGLOAD.MEDIUM,
    splittable: true, dependencies: [],
  };
  const [form, setForm] = useState(initial || def);
  const set = (k, v) => setForm((f) => ({ ...f, [k]: v }));

  const toggleDep = (id) => {
    const deps = form.dependencies || [];
    set("dependencies", deps.includes(id) ? deps.filter((d) => d !== id) : [...deps, id]);
  };

  const handleSave = () => {
    if (!form.name.trim()) return alert("Task name is required");
    if (!form.subject.trim()) return alert("Subject is required");
    if (form.duration <= 0) return alert("Duration must be > 0");
    onSave(form);
  };

  return (
    <div style={{
      position: "fixed", inset: 0, background: "#000a", zIndex: 9998,
      display: "flex", alignItems: "center", justifyContent: "center",
    }} onClick={onClose}>
      <div className="fadeIn" style={{
        background: "var(--surface)", border: "1px solid var(--border)",
        borderRadius: 20, padding: 28, width: 560, maxHeight: "90vh", overflowY: "auto",
      }} onClick={(e) => e.stopPropagation()}>
        <div style={{ fontFamily: "var(--font-display)", fontWeight: 800, fontSize: 20, marginBottom: 24 }}>
          {initial ? "Edit Task" : "New Task"}
        </div>

        <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 16 }}>
          <div style={{ gridColumn: "1/-1" }}>
            <label>Task Name</label>
            <input value={form.name} onChange={(e) => set("name", e.target.value)} placeholder="e.g. OS Assignment 2" />
          </div>
          <div>
            <label>Subject / Category</label>
            <input value={form.subject} onChange={(e) => set("subject", e.target.value)} placeholder="e.g. Operating Systems" />
          </div>
          <div>
            <label>Deadline</label>
            <input type="datetime-local" value={form.deadline} onChange={(e) => set("deadline", e.target.value)} />
          </div>
          <div>
            <label>Estimated Duration (hours)</label>
            <input type="number" min={0.5} max={40} step={0.5} value={form.duration} onChange={(e) => set("duration", Number(e.target.value))} />
          </div>
          <div>
            <label>Priority</label>
            <select value={form.priority} onChange={(e) => set("priority", Number(e.target.value))}>
              <option value={1}>Low</option>
              <option value={2}>Medium</option>
              <option value={3}>High</option>
              <option value={4}>Critical</option>
            </select>
          </div>
          <div>
            <label>Cognitive Load</label>
            <select value={form.cognitiveLoad} onChange={(e) => set("cognitiveLoad", Number(e.target.value))}>
              <option value={1}>Low</option>
              <option value={2}>Medium</option>
              <option value={3}>High</option>
            </select>
          </div>
          <div style={{ gridColumn: "1/-1", display: "flex", alignItems: "center", gap: 10 }}>
            <input type="checkbox" id="split" checked={form.splittable} onChange={(e) => set("splittable", e.target.checked)} style={{ width: "auto" }} />
            <label htmlFor="split" style={{ textTransform: "none", letterSpacing: 0, color: "var(--text)", fontSize: 13 }}>
              Allow splitting into multiple sessions
            </label>
          </div>
          {tasks.filter((t) => t.id !== form.id).length > 0 && (
            <div style={{ gridColumn: "1/-1" }}>
              <label>Dependencies (this task requires these to be done first)</label>
              <div style={{ display: "flex", gap: 8, flexWrap: "wrap", marginTop: 4 }}>
                {tasks.filter((t) => t.id !== form.id).map((t) => (
                  <button key={t.id} onClick={() => toggleDep(t.id)} style={{
                    background: (form.dependencies || []).includes(t.id) ? "var(--accent2)33" : "var(--surface2)",
                    color: (form.dependencies || []).includes(t.id) ? "var(--accent2)" : "var(--muted)",
                    border: `1px solid ${(form.dependencies || []).includes(t.id) ? "var(--accent2)66" : "var(--border)"}`,
                    borderRadius: 8, padding: "4px 12px", fontSize: 12, cursor: "pointer",
                  }}>{t.name}</button>
                ))}
              </div>
            </div>
          )}
        </div>

        <div style={{ display: "flex", gap: 10, marginTop: 24, justifyContent: "flex-end" }}>
          <Btn onClick={onClose} variant="secondary">Cancel</Btn>
          <Btn onClick={handleSave} variant="primary">{initial ? "Update" : "Add Task"}</Btn>
        </div>
      </div>
    </div>
  );
}

// ─────────────────────────────────────────────
// SLOT FORM MODAL
// ─────────────────────────────────────────────

function SlotForm({ onSave, onClose }) {
  const [form, setForm] = useState({
    label: "Study Block", dayOfWeek: 1, startHour: 9, endHour: 12, energy: ENERGY.MEDIUM, enabled: true,
  });
  const set = (k, v) => setForm((f) => ({ ...f, [k]: v }));

  const handleSave = () => {
    if (form.endHour <= form.startHour) return alert("End hour must be after start hour");
    onSave(form);
  };

  return (
    <div style={{
      position: "fixed", inset: 0, background: "#000a", zIndex: 9998,
      display: "flex", alignItems: "center", justifyContent: "center",
    }} onClick={onClose}>
      <div className="fadeIn" style={{
        background: "var(--surface)", border: "1px solid var(--border)",
        borderRadius: 20, padding: 28, width: 420,
      }} onClick={(e) => e.stopPropagation()}>
        <div style={{ fontFamily: "var(--font-display)", fontWeight: 800, fontSize: 20, marginBottom: 24 }}>New Time Slot</div>

        <div style={{ display: "flex", flexDirection: "column", gap: 14 }}>
          <div>
            <label>Label</label>
            <input value={form.label} onChange={(e) => set("label", e.target.value)} placeholder="e.g. Morning Focus" />
          </div>
          <div>
            <label>Day of Week</label>
            <select value={form.dayOfWeek} onChange={(e) => set("dayOfWeek", Number(e.target.value))}>
              {DAY_NAMES_FULL.map((d, i) => <option key={i} value={i}>{d}</option>)}
            </select>
          </div>
          <div style={{ display: "grid", gridTemplateColumns: "1fr 1fr", gap: 12 }}>
            <div>
              <label>Start Hour (0-23)</label>
              <input type="number" min={0} max={23} value={form.startHour} onChange={(e) => set("startHour", Number(e.target.value))} />
            </div>
            <div>
              <label>End Hour (0-23)</label>
              <input type="number" min={1} max={24} value={form.endHour} onChange={(e) => set("endHour", Number(e.target.value))} />
            </div>
          </div>
          <div>
            <label>Energy Level</label>
            <select value={form.energy} onChange={(e) => set("energy", Number(e.target.value))}>
              <option value={1}>Low Energy</option>
              <option value={2}>Medium Energy</option>
              <option value={3}>High Energy</option>
            </select>
          </div>
        </div>

        <div style={{ display: "flex", gap: 10, marginTop: 24, justifyContent: "flex-end" }}>
          <Btn onClick={onClose} variant="secondary">Cancel</Btn>
          <Btn onClick={handleSave} variant="primary">Add Slot</Btn>
        </div>
      </div>
    </div>
  );
}
