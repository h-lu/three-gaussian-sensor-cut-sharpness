module

public import Statement
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Representation checks for future proofs

These are proposition values and auxiliary data only. None is assumed, proved,
or imported by either side of the comparison. The statements distinguish
identifications of the model from the three results to be proved later.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory Module Filter
open scoped unitInterval ENNReal

namespace ThreeSensors.Plan

/-- Equation (2.1), using total kernels on words with mass one on each alphabet. -/
structure Channels (M : Model) where
  alphabet : Sensor → Set Word
  prefixFree : ∀ i, IsPrefixFree (alphabet i)
  nonemptyWords : ∀ i, [] ∉ alphabet i
  encoder : (i : Sensor) → Kernel (Vec (M.m i)) Word
  stochastic : ∀ i, IsMarkovKernel (encoder i)
  supported : ∀ i x, encoder i x (alphabet i) = 1
  decoder : Kernel (Sensor → Word) (Vec M.s)
  stochasticDecoder : IsMarkovKernel decoder

/-- Conditioning here fixes a supported reading. It does not use an a.e. version
of a regular conditional distribution. -/
def SameExperiment {M : Model} (c : M.Policy) (k : Channels M) : Prop :=
  c.alphabet = k.alphabet ∧ ∀ x : M.X,
    seedLaw.map (fun u =>
      (M.messages c (x, u), c.decode (M.messages c (x, u), u.2))) =
    (Measure.pi fun i => k.encoder i (M.reading i x)).compProd k.decoder

/-- Two directions, preserving the complete joint output, not just its marginals. -/
def seedRepresentation : Prop :=
  ∀ M : Model, (∀ c : M.Policy, ∃ k : Channels M, SameExperiment c k) ∧
    (∀ k : Channels M, ∃ c : M.Policy, SameExperiment c k)

/-- Measurability and normalization needed for integrals in Definition 2.1. -/
def measurableExperiment : Prop :=
  ∀ M : Model, M.Valid → IsProbabilityMeasure M.law ∧
    ∀ c : M.Policy, Measurable (M.messages c) ∧ Measurable (M.error c) ∧
      ∀ i, Measurable (M.bits c i)

/-- Equations (2.6) and (2.7) for the canonical quotient presentation. -/
def graphIdentities : Prop :=
  ∀ M : Model, M.Valid →
    (∀ x v, M.A x = M.B v ↔ (x, v) ∈ M.graph) ∧
    Function.Surjective M.A ∧ Function.Injective M.B ∧
    LinearMap.ker (M.D.comp M.A) = M.X ∧
    ∀ S : Finset Sensor, M.cutRank S =
      finrank ℝ (LinearMap.range M.B ⊓ (⨆ i ∈ S, M.U i) : Submodule ℝ M.EquationSpace)

/-- The use of extended reals must preserve the ordinary real minima and limits.
The estimate concerns only the existence of a linear upper bound. -/
def finitePrice : Prop :=
  ∀ M : Model, M.Valid → ∀ p : Triple, 0 ≤ p →
    (∀ b : ℝ, M.operationalCost p b < ∞) ∧
    (∃ K : ℝ, ∀ᶠ b : ℝ in atTop, M.normalizedCost p b ≤ ENNReal.ofReal K) ∧
    M.lowerCost p < ∞

/-- A maximum exists even if every multiplicity vanishes. -/
def spectralMaximum : Prop :=
  ∀ (m : ℕ) (Γ : End ℝ (Vec m)), maxMultiplicity Γ ≤ m ∧
    (∃ t : ℚ, multiplicity Γ t = maxMultiplicity Γ) ∧
    (maxMultiplicity Γ = 0 ↔ ∀ t : ℚ, LinearMap.ker (Γ - (t : ℝ) • LinearMap.id) = ⊥)

/-- Check the embedding, the output formula and the centered specialization.
The compared spectral corollary itself permits every nonsingular Gaussian pair. -/
def pairIdentification : Prop :=
  ∀ (m : ℕ) (μ : Measure (Vec m × Vec m)) (Γ : End ℝ (Vec m)),
    let M := spectralModel μ Γ
    (∀ x y : Vec m, sumReadings m (x, y) = ![x, y, x + y] ∧
      M.F ((sumReadings m).rangeRestrict (x, y)) = x + Γ y) ∧
    (IsGaussian μ → μ.support = Set.univ → (∫ z, z ∂μ) = 0 → M.Valid)

/-- Moving between the supported subspace and the ambient readings. -/
def ambientSupport : Prop :=
  ∀ M : Model, M.Valid →
    let ν := M.μ.map M.X.subtype
    IsGaussian ν ∧ ν.support = (M.X : Set (Readings M.m)) ∧
      Integrable id ν ∧ (∫ x, x ∂ν) = 0

/-- Any independent system of equations for the same graph gives isomorphic
equation and output quotient spaces, with the signs fixed by (2.6). -/
def changeOfEquations : Prop :=
  ∀ (M : Model) (r : ℕ) (T : Readings M.m × Vec M.s →ₗ[ℝ] Vec r),
    Function.Surjective T → LinearMap.ker T = M.graph →
      ∃ e : M.EquationSpace ≃ₗ[ℝ] Vec r,
        (∀ x v, e (M.A x - M.B v) = T (x, v)) ∧
        ∃ f : (M.EquationSpace ⧸ LinearMap.range M.B) ≃ₗ[ℝ]
            (Vec r ⧸ (LinearMap.range M.B).map e.toLinearMap),
          ∀ z, f (M.D z) = ((LinearMap.range M.B).map e.toLinearMap).mkQ (e z)

/-- Literal real-valued infimum of the costs in the paper, for the next check only. -/
def realCost (M : Model) (p : Triple) (b : ℝ) : ℝ :=
  sInf {t | ∃ c : M.Policy, M.FiniteLengths c ∧ M.MSE b c ∧ cost p (M.lengths c) = t}

/-- Comparison of the two cost conventions at finite precision and at infinity. -/
def realPriceAgreement : Prop :=
  ∀ M : Model, M.Valid → ∀ p : Triple, 0 ≤ p →
    let h : ℝ → ℝ := fun b => realCost M p b / b
    (∀ b, M.operationalCost p b = ENNReal.ofReal (realCost M p b)) ∧
    M.lowerCost p = ENNReal.ofReal (liminf h atTop) ∧
    ∀ r : ℝ, 0 ≤ r → (Tendsto h atTop (nhds r) ↔
      Tendsto (M.normalizedCost p) atTop (nhds (ENNReal.ofReal r)))

/-- A translation can be applied separately to the readings and the output.
The experiment has the same length vector and the same distribution of error. -/
def translatesPolicies (M N : Model) : Prop :=
  ∀ c : M.Policy, M.FiniteLengths c →
    ∃ d : N.Policy, N.FiniteLengths d ∧ N.lengths d = M.lengths c ∧
      N.law.map (N.error d) = M.law.map (M.error c) ∧
      ∀ b, N.Uniform b d ↔ M.Uniform b c

/-- Remove the mean in the spectral family without assuming independence of the pair. -/
def centerPair : Prop :=
  ∀ (m : ℕ) (μ : Measure (Vec m × Vec m)) (Γ : End ℝ (Vec m)),
    IsGaussian μ → μ.support = Set.univ →
    let M := spectralModel μ Γ
    let N := spectralModel (μ.map fun x => x - (∫ y, y ∂μ)) Γ
    N.Valid ∧ translatesPolicies M N ∧ translatesPolicies N M

end ThreeSensors.Plan
