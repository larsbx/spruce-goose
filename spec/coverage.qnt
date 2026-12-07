// Coverage goals for model-based testing. Each goal is a state predicate;
// tools/spruce.py `cover` asks the simulator for a behavior violating
// not(goal), so the trace it gets back ends exactly where the goal holds, and
// replays it through the implementation like any MBT trace. Uniform random
// simulation reaches some of these rarely (crash-heavy runs seldom complete);
// asking for them by name makes their coverage a gate, not luck.
module coverage {
  import supervisor(WORKERS = Set(0, 1, 2), JOBS = Set(0, 1, 2, 3, 4)).* from "./supervisor"

  def busyCount: int = WORKERS.filter(w => held(slot.get(w)) >= 0).size()

  // Every worker Down at once: no capacity left until a Restart.
  val allDown: bool = downCount == WORKERS.size()
  // A crash next to live work: one worker Down while another holds a job.
  val crashBesideBusy: bool = downCount > 0 and busyCount > 0
  // A Restart that lands with a backlog: restarted, and two or more jobs ready.
  val restartWithBacklog: bool = restarts > 0 and ready.size() >= 2 and downCount == 0
  // Full parallelism: every worker busy.
  val allBusy: bool = busyCount == WORKERS.size()
  // A job crashes more than once overall, and the work still finishes.
  val doneDespiteCrashes: bool = done == JOBS and crashes >= 3
  // Everything finished, every crash restarted, nothing left anywhere.
  val quiescent: bool = done == JOBS and crashes > 0 and crashes == restarts

  val notAllDown: bool = not(allDown)
  val notCrashBesideBusy: bool = not(crashBesideBusy)
  val notRestartWithBacklog: bool = not(restartWithBacklog)
  val notAllBusy: bool = not(allBusy)
  val notDoneDespiteCrashes: bool = not(doneDespiteCrashes)
  val notQuiescent: bool = not(quiescent)
}
