module

import Lean
import all Solution

/-! Readback of elaborated propositions, separate from the compared files. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  for (goal, target) in [
      (``ThreeSensors.theorem_2_4_goal, ``ThreeSensors.theorem_2_4),
      (``ThreeSensors.corollary_2_5_goal, ``ThreeSensors.corollary_2_5),
      (``ThreeSensors.corollary_3_1_goal, ``ThreeSensors.corollary_3_1)] do
    let some (.defnInfo g) := env.find? goal | throwError "missing proposition {goal}"
    let some (.thmInfo t) := env.find? target | throwError "missing theorem {target}"
    unless g.type == .sort .zero && Expr.equal g.value t.type do
      throwError "different statement at {target}"
    logInfo m!"Exact expression match for {target} and {goal}"

#print axioms ThreeSensors.theorem_2_4
#print axioms ThreeSensors.corollary_2_5
#print axioms ThreeSensors.corollary_3_1
