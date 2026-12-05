// Closed instances for simulation and MBT generation.
module small {
  import supervisor(WORKERS = Set(0, 1), JOBS = Set(0, 1, 2)).* from "./supervisor"
}
module medium {
  import supervisor(WORKERS = Set(0, 1, 2), JOBS = Set(0, 1, 2, 3, 4)).* from "./supervisor"
}
