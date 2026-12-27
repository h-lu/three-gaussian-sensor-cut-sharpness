module

import all Foundations
import Mathlib.InformationTheory.Coding.Kraft
meta import Statement
meta import Mathlib.Data.Fintype.Powerset

/-! Inspect library interfaces and the finite index sets, with no candidate proofs. -/
set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory Module ThreeSensors
open scoped unitInterval

variable (M : Model) (A : Set Word) (m : ℕ)

#synth FiniteDimensional ℝ M.X
#synth FiniteDimensional ℝ M.EquationSpace
#synth FiniteDimensional ℝ (M.EquationSpace ⧸ LinearMap.range M.B)
#synth FiniteDimensional ℚ (ℚ × ℚ)
#synth BorelSpace M.X
#synth StandardBorelSpace M.X
#synth CompleteSpace M.X
#synth StandardBorelSpace (Vec m)
#synth StandardBorelSpace (Vec m × Vec m)
#synth Countable Word
#synth Countable A
#synth MeasurableSingletonClass Word
#synth StandardBorelSpace Word
#synth StandardBorelSpace A
#synth StandardBorelSpace (Sensor → Word)
#synth StandardBorelSpace Seeds
#synth IsProbabilityMeasure (volume : Measure I)
#synth IsProbabilityMeasure (Measure.pi fun _ : Sensor => (volume : Measure I))
#synth IsProbabilityMeasure ((Measure.pi fun _ : Sensor => (volume : Measure I)).prod
  (volume : Measure I))
#synth MeasurableSpace M.Trial
#synth Fintype Block
#eval Fintype.card Sensor
#eval Fintype.card (Finset Sensor)
#eval Fintype.card Block
#eval Fintype.card (Finset Block)
#check Kernel.exists_measurable_map_eq_unitInterval
#check Measure.compProd_apply
#check Measure.pi_pi
#check IsPrefixFree.tsum_one_div_card_pow_length_le_one
#check Submodule.finrank_quotient_add_finrank
#check LinearMap.ker
#check Set.extremePoints
#check Filter.liminf
#check Asymptotics.IsLittleO
#check IsAlgebraic
#print ProbabilityTheory.IsGaussian
#print InformationTheory.IsPrefixFree
#print ThreeSensors.wordMeasurable
