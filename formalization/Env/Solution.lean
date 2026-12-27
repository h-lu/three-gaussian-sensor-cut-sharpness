module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.RingTheory.Algebraic.Basic

/-! A library compatibility test, independent of the three research statements. -/
public section
open MeasureTheory ProbabilityTheory InformationTheory Module
open scoped unitInterval

/-- Check that Gaussian probability, product seeds, the kernel representation,
Kraft's inequality and quotient dimension are available together. -/
theorem SensorEnvironment.test (μ : Measure ℝ) [IsGaussian μ]
    (κ : Kernel ℝ ℝ) [IsMarkovKernel κ]
    (C : Set (List Bool)) (hC : IsPrefixFree C) (E : Submodule ℚ (ℚ × ℚ)) :
    IsProbabilityMeasure (μ.prod (Measure.pi fun _ : Fin 4 => (volume : Measure I))) ∧
    (∃ f : ℝ → I → ℝ, Measurable (Function.uncurry f) ∧ ∀ x, volume.map (f x) = κ x) ∧
    (∑' w : C, (1 / (Fintype.card Bool : ℝ)) ^ (w : List Bool).length) ≤ 1 ∧
    finrank ℚ ((ℚ × ℚ) ⧸ E) + finrank ℚ E = finrank ℚ (ℚ × ℚ) :=
  ⟨inferInstance, κ.exists_measurable_map_eq_unitInterval,
    hC.tsum_one_div_card_pow_length_le_one, E.finrank_quotient_add_finrank⟩
