module

import all BMO5.Aperiodic
import all BMO5.Arith
import all BMO5.Balance
import all BMO5.Barrier
import all BMO5.Blocks
import all BMO5.Capacity
import all BMO5.ChartJoint
import all BMO5.ChartLift
import all BMO5.Charts
import all BMO5.Clock
import all BMO5.Control
import all BMO5.Correction
import all BMO5.Distinct
import all BMO5.Dynamics
import all BMO5.Forest
import all BMO5.Gates
import all BMO5.Interface
import all BMO5.Inverse
import all BMO5.Lift
import all BMO5.Limit
import all BMO5.Machine
import all BMO5.Modular
import all BMO5.Normal
import all BMO5.Obstacles
import all BMO5.Returns
import all BMO5.Rotation
import all BMO5.Sweeps
import all BMO5.Tables
import all BMO5.Tape
import all BMO5.Universal
import all BMO5
import all Solution
meta import Lean

#print axioms BMO5.infinite_accumulation
#print axioms BMO5.aperiodic
#print axioms BMO5.no_periodic_shadow
#print axioms BMO5.fatal_progressions
#print axioms BMO5.noChartTrap
#print axioms BMO5.counter_separation
#print axioms BMO5.blank_dynamics

set_option maxHeartbeats 0 in
open Lean in
run_cmd do
  let env ← getEnv
  let permitted : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let isProjectModule (m : Name) : Bool := (`BMO5).isPrefixOf m || m == `Solution
  for m in env.header.moduleNames do
    if isProjectModule m && !env.header.imports.any (fun i => i.module == m && i.importAll) then
      throwError "scripts/Audit.lean must `import all {m}`"
  let mut audited : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless isProjectModule m do continue
    for c in data.constNames do
      let used ← collectAxioms c
      let extra := used.filter fun ax => !permitted.contains ax
      unless extra.isEmpty do
        throwError "{c} (module {m}) depends on {extra} outside {permitted}"
      audited := audited + 1
  if audited == 0 then
    throwError "no project declarations were found to audit"
  logInfo m!"Checked {audited} declarations against {permitted}"
