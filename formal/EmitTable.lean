import Rotation.HalfSource
open Rotation.HalfSource

/-- Emit the executable tie rule, separately from all proof modules. -/
def main : IO Unit := do
  IO.println "x_ticks,primary,secondary"
  for n in [1024:2049] do
    let i := primary n
    IO.println s!"{n},{8*i},{8*(n-7*i)}"
