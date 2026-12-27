module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.Coding.PrefixFree
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# When are cuts sharp for three Gaussian sensors?

Haibo Lu, frozen manuscript 311b076306ad1cca72585e61ca03b5ca3a4ea901.
Proposition definitions for Theorem 2.4 and Corollaries 2.5 and 3.1.
All three proofs are open. Each policy uses one sample at one real precision.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory Filter Asymptotics Module
open scoped unitInterval ENNReal Topology

namespace ThreeSensors

/-- Sensors 1, 2, 3 in the paper have indices 0, 1, 2 here. -/
abbrev Sensor := Fin 3

/-- Real budgets, expected lengths and prices have one entry per sensor. -/
abbrev Triple := Sensor → ℝ

/-- Euclidean coordinates, also in dimension zero. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The ambient direct sum W of the three reading spaces. -/
abbrev Readings (m : Sensor → ℕ) := (i : Sensor) → Vec (m i)

/-- The observation law lives on its specified linear support X.
The target is defined on X itself. The assumptions are in Model.Valid. -/
structure Model where
  m : Sensor → ℕ
  s : ℕ
  X : Submodule ℝ (Readings m)
  F : X →ₗ[ℝ] Vec s
  μ : Measure X

/-- A finite binary string. Membership in a policy alphabet excludes the empty string. -/
abbrev Word := List Bool

/-- All subsets of the countable word space are measurable. -/
scoped instance wordMeasurable : MeasurableSpace Word := ⊤

/-- In particular singletons in the word space are measurable. -/
scoped instance wordSingleton : MeasurableSingletonClass Word := ⟨fun _ => trivial⟩

/-- Three encoder seeds and a separate decoder seed, all in the unit interval. -/
abbrev Seeds := (Sensor → I) × I

/-- The four seeds are independent uniforms. -/
def seedLaw : Measure Seeds :=
  (Measure.pi fun _ : Sensor => (volume : Measure I)).prod (volume : Measure I)

/-- The seven nonempty sensor subsets indexing the ordinary weights. -/
abbrev Block := {S : Finset Sensor // S.Nonempty}

namespace Model

variable (M : Model)

/-- The local reading projection restricted to X. -/
def reading (i : Sensor) : M.X →ₗ[ℝ] Vec (M.m i) :=
  (LinearMap.proj i).domRestrict M.X

/-- Section 2.1. A centered Gaussian probability of full support on X, with redundant
local and target coordinates removed. X may be a proper subspace of W. -/
def Valid : Prop :=
  IsGaussian M.μ ∧ M.μ.support = Set.univ ∧
  Integrable id M.μ ∧ (∫ x, x ∂M.μ) = 0 ∧
  (∀ i, Function.Surjective (M.reading i)) ∧ Function.Surjective M.F

/-- One simultaneous use of (2.1). Each local map sees only its own reading and seed.
The decoder sees only the three words and its own seed. Each alphabet is agreed
before observing the sample. All maps are jointly measurable in their arguments. -/
structure Policy where
  alphabet : Sensor → Set Word
  prefixFree : ∀ i, IsPrefixFree (alphabet i)
  nonemptyWords : ∀ i, [] ∉ alphabet i
  send : (i : Sensor) → Vec (M.m i) × I → Word
  send_measurable : ∀ i, Measurable (send i)
  send_mem : ∀ i x, send i x ∈ alphabet i
  decode : (Sensor → Word) × I → Vec M.s
  decode_measurable : Measurable decode

/-- A single supported input together with the private randomness. -/
abbrev Trial := M.X × Seeds

/-- Product with the joint observation law makes the seeds independent of the sample. -/
def law : Measure M.Trial := M.μ.prod seedLaw

/-- The three separate messages produced in one trial. -/
def messages (c : M.Policy) (ω : M.Trial) (i : Sensor) : Word :=
  c.send i (M.reading i ω.1, ω.2.1 i)

/-- The realized word length in bits. -/
def bits (c : M.Policy) (i : Sensor) (ω : M.Trial) : ℝ :=
  (M.messages c ω i).length

/-- The required finiteness of all three means, including at zero prices. -/
def FiniteLengths (c : M.Policy) : Prop := ∀ i, Integrable (M.bits c i) M.law

/-- Rᵢ, used only on policies with integrable lengths. -/
def lengths (c : M.Policy) (i : Sensor) : ℝ := ∫ ω, M.bits c i ω ∂M.law

/-- Euclidean reconstruction error on the original, unrounded target. -/
def error (c : M.Policy) (ω : M.Trial) : ℝ :=
  ‖c.decode (M.messages c ω, ω.2.2) - M.F ω.1‖

/-- Definition 2.1. Integrability prevents the default integral of a divergent loss. -/
def MSE (b : ℝ) (c : M.Policy) : Prop :=
  Integrable (fun ω => M.error c ω ^ 2) M.law ∧
  (∫ ω, M.error c ω ^ 2 ∂M.law) ≤ (2 : ℝ) ^ (-2 * b)

/-- The almost sure error variant under the full joint law. -/
def AlmostSure (b : ℝ) (c : M.Policy) : Prop :=
  ∀ᵐ ω ∂M.law, M.error c ω ≤ (2 : ℝ) ^ (-b)

/-- All three encoders and the decoder ignore their seeds at every input. -/
def Deterministic (c : M.Policy) : Prop :=
  (∀ i x u v, c.send i (x, u) = c.send i (x, v)) ∧
  (∀ w u v, c.decode (w, u) = c.decode (w, v))

/-- The deterministic construction must work at every point of X, even in null cells. -/
def Uniform (b : ℝ) (c : M.Policy) : Prop :=
  M.Deterministic c ∧ ∀ x : M.X, ∀ u : Seeds, M.error c (x, u) ≤ (2 : ℝ) ^ (-b)

/-- The one-sided rates (2.2) along b. A common policy meets all three bounds
at each required precision, and can have its own alphabets. -/
def Along (criterion : ℝ → M.Policy → Prop) (a : Triple)
    {ι : Type} (l : Filter ι) (b : ι → ℝ) : Prop :=
  ∃ h : Sensor → ι → ℝ, (∀ i, h i =o[l] b) ∧
    ∀ᶠ n in l, ∃ c : M.Policy, M.FiniteLengths c ∧ criterion (b n) c ∧
      ∀ i, M.lengths c i ≤ a i * b n + h i n

/-- Policies at every sufficiently large real precision. -/
def full (criterion : ℝ → M.Policy → Prop) : Set Triple :=
  {a | 0 ≤ a ∧ M.Along criterion a atTop (id : ℝ → ℝ)}

/-- Policies along some sequence of real precisions tending to infinity. -/
def sequential (criterion : ℝ → M.Policy → Prop) : Set Triple :=
  {a | 0 ≤ a ∧ ∃ b : ℕ → ℝ, Tendsto b atTop atTop ∧ M.Along criterion a atTop b}

/-- Uniform deterministic codes with a single finite additive bound for this budget. -/
def BoundedOverhead (a : Triple) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b : ℝ in atTop,
    ∃ c : M.Policy, M.FiniteLengths c ∧ M.Uniform b c ∧
      ∀ i, M.lengths c i ≤ a i * b + K

/-- X_S consists of the supported variations that vanish outside S. -/
def variations (S : Finset Sensor) : Submodule ℝ M.X :=
  ⨅ i ∉ S, LinearMap.ker (M.reading i)

/-- The real dimension of the target variation on a cut. -/
def cutRank (S : Finset Sensor) : ℕ := finrank ℝ ((M.variations S).map M.F)

/-- All seven nonempty cut bounds, with the vacuous empty cut of Definition 2.1. -/
def cuts : Set Triple :=
  {a | ∀ S : Finset Sensor, (M.cutRank S : ℝ) ≤ ∑ i ∈ S, a i}

/-- Coordinatewise minimal points of the cuts, including nonvertices. -/
def minimal : Set Triple :=
  {a ∈ M.cuts | ∀ a' ∈ M.cuts, a' ≤ a → a' = a}

/-- The graph as a subspace of the full observation and target product. -/
def graph : Submodule ℝ (Readings M.m × Vec M.s) :=
  LinearMap.range (M.X.subtype.prod M.F)

/-- Canonical space P of independent equations in (2.6). -/
abbrev EquationSpace := (Readings M.m × Vec M.s) ⧸ M.graph

/-- A x is the class of (x,0) modulo the graph. -/
def A : Readings M.m →ₗ[ℝ] M.EquationSpace :=
  M.graph.mkQ.comp (LinearMap.inl ℝ _ _)

/-- B v is the class of (0,-v), so A x = B v means (x,v) is in the graph. -/
def B : Vec M.s →ₗ[ℝ] M.EquationSpace :=
  -(M.graph.mkQ.comp (LinearMap.inr ℝ _ _))

/-- D projects P modulo the target image. -/
def D : M.EquationSpace →ₗ[ℝ] M.EquationSpace ⧸ LinearMap.range M.B :=
  (LinearMap.range M.B).mkQ

/-- Uᵢ is the image of the ith block of A, with the other readings set to zero. -/
def U (i : Sensor) : Submodule ℝ M.EquationSpace :=
  LinearMap.range (M.A.comp (LinearMap.single ℝ (fun j => Vec (M.m j)) i))

/-- L_S, the entire common image of the sensors in S. -/
def common (S : Block) : Submodule ℝ M.EquationSpace :=
  ⨅ i ∈ S.val, M.U i

/-- L_* supplies x, y and x+y at the three sensors in that order. -/
def mixedPairs : Set (M.EquationSpace × M.EquationSpace) :=
  {p | p.1 ∈ M.U 0 ∧ p.2 ∈ M.U 1 ∧ p.1 + p.2 ∈ M.U 2}

/-- L_*(E). Coefficients range over a rational subspace, the output span is real. -/
def mixed (E : Submodule ℚ (ℚ × ℚ)) : Submodule ℝ M.EquationSpace :=
  Submodule.span ℝ {v | ∃ c ∈ E, ∃ p ∈ M.mixedPairs,
    v = (c.1 : ℝ) • p.1 + (c.2 : ℝ) • p.2}

/-- The right side of (2.9), with the sum taken before projection by D. -/
def quotientRank (J : Finset Block) (E : Submodule ℚ (ℚ × ℚ)) : ℕ :=
  finrank ℝ ((M.mixed E ⊔ ⨆ S ∈ J, M.common S).map M.D)

/-- Definition 2.3. The same seven z_S and one z_* must satisfy all demands
and all rank tests, including the empty collection, E=0, every rational line
(in particular the vertical one) and the full plane. -/
def program : Set Triple :=
  {a | 0 ≤ a ∧ ∃ (z : Block → ℝ) (star : ℝ), 0 ≤ z ∧ 0 ≤ star ∧
    (∀ i, (finrank ℝ (M.U i) : ℝ) - a i ≤
      star + ∑ S : Block, if i ∈ S.val then z S else 0) ∧
    ∀ (J : Finset Block) (E : Submodule ℚ (ℚ × ℚ)),
      (finrank ℚ E : ℝ) * star + ∑ S ∈ J, z S ≤ (M.quotientRank J E : ℝ)}

/-- Existence of an independent row presentation (2.6) with real algebraic
entries on both sides. The equality of solution sets is required on all of W × ℝˢ. -/
def AlgebraicGraph : Prop :=
  ∃ (r : ℕ) (a : Fin r → (i : Sensor) → Fin (M.m i) → ℝ) (b : Fin r → Fin M.s → ℝ),
    (∀ j i k, IsAlgebraic ℚ (a j i k)) ∧ (∀ j k, IsAlgebraic ℚ (b j k)) ∧
    LinearIndependent ℝ (fun j => (a j, -b j)) ∧
    ∀ (x : Readings M.m) (v : Vec M.s), (x, v) ∈ M.graph ↔
      ∀ j, (∑ i, ∑ k, a j i k * x i k) = ∑ k, b j k * v k

end Model

/-- Weighted sum pᵀa in real coordinates. -/
def cost (p a : Triple) : ℝ := ∑ i, p i * a i

namespace Model

variable (M : Model)

/-- Minimum on the cut polyhedron. Corollary 2.5 below includes its attainment. -/
def cutMinimum (p : Triple) : ℝ := sInf (cost p '' M.cuts)

/-- The entire minimizing face, which can be unbounded. -/
def face (p : Triple) : Set Triple := {a ∈ M.cuts | cost p a = M.cutMinimum p}

/-- L_b(p) for p ≥ 0. Extended nonnegative reals give an empty infimum value of ∞.
Only the error and finite expected lengths constrain the policies. -/
def operationalCost (p : Triple) (b : ℝ) : ℝ≥0∞ :=
  ⨅ c : M.Policy, ⨅ _ : M.FiniteLengths c ∧ M.MSE b c,
    ENNReal.ofReal (cost p (M.lengths c))

/-- L_b(p)/b, used only at positive precisions in the limit at +∞. -/
def normalizedCost (p : Triple) (b : ℝ) : ℝ≥0∞ :=
  M.operationalCost p b / ENNReal.ofReal b

/-- The lower limit over all real precisions. -/
def lowerCost (p : Triple) : ℝ≥0∞ := liminf (M.normalizedCost p) atTop

end Model

/-! ## The spectral family -/

/-- The linear embedding of a pair as the readings X, Y, X+Y. -/
def sumReadings (m : ℕ) : Vec m × Vec m →ₗ[ℝ] Readings (fun _ => m) :=
  let x := LinearMap.fst ℝ (Vec m) (Vec m)
  let y := LinearMap.snd ℝ (Vec m) (Vec m)
  LinearMap.pi ![x, y, x + y]

/-- The specific support, pushforward law and target X+ΓY of Corollary 3.1. -/
def spectralModel {m : ℕ} (μ : Measure (Vec m × Vec m)) (Γ : End ℝ (Vec m)) : Model where
  m := fun _ => m
  s := m
  X := LinearMap.range (sumReadings m)
  F :=
    let coord : Sensor → (Readings (fun _ => m) →ₗ[ℝ] Vec m) := fun i => LinearMap.proj i
    (coord 0 + Γ.comp (coord 1)).domRestrict (sumReadings m).range
  μ := μ.map (sumReadings m).rangeRestrict

/-- Real geometric multiplicity at a rational scalar, zero off the spectrum. -/
def multiplicity {m : ℕ} (Γ : End ℝ (Vec m)) (t : ℚ) : ℕ :=
  finrank ℝ (LinearMap.ker (Γ - (t : ℝ) • LinearMap.id))

/-- d. This nonempty set of natural dimensions is bounded by m. -/
def maxMultiplicity {m : ℕ} (Γ : End ℝ (Vec m)) : ℕ := sSup (Set.range (multiplicity Γ))

/-- At least one of the three special rational scalars realizes d. -/
def SpecialMax {m : ℕ} (Γ : End ℝ (Vec m)) : Prop :=
  ∃ t ∈ ({-1, 1 / 2, 2} : Set ℚ), multiplicity Γ t = maxMultiplicity Γ

/-- A permutation of (u,m-u,m-u), with subtraction in ℝ. -/
def permutedBudget (m : ℕ) (u : ℝ) (perm : Equiv.Perm Sensor) : Triple :=
  fun i => if perm i = 0 then u else (m : ℝ) - u

/-- Half a dimension, with real division even when m is odd. -/
def halfDimension (m : ℕ) : ℝ := (m : ℝ) / 2

/-- The unit-price cut prediction 3m/2 in the spectral family. -/
def sumBenchmark (m : ℕ) : ℝ := 3 * halfDimension m

/-! ## Proposition values only. No proofs are asserted. -/

/-- Theorem 2.4, p. 7. The program is sufficient everywhere and necessary on
minimal cuts and at zero or full local budgets. The constructive conclusions
use deterministic local codes and pointwise error throughout the support. -/
def theorem_2_4_goal : Prop :=
    ∀ M : Model, M.Valid →
      M.program ⊆ M.full M.MSE ∧
      M.full M.MSE ⊆ M.sequential M.MSE ∧
      M.sequential M.MSE ⊆ M.cuts ∧
      M.sequential M.MSE ∩ M.minimal = M.program ∩ M.minimal ∧
      (∀ a ∈ M.sequential M.MSE,
        (∃ i, a i = 0 ∨ (M.m i : ℝ) ≤ a i) → a ∈ M.program) ∧
      (∀ a ∈ M.program, a ∈ M.full M.Uniform) ∧
      (M.AlgebraicGraph → ∀ a ∈ M.program, M.BoundedOverhead a)

/-- Corollary 2.5, p. 7. The vertex test and the price test, including zero prices.
In the equality case the full limit has the specified value. -/
def corollary_2_5_goal : Prop :=
    ∀ M : Model, M.Valid →
      (M.full M.MSE = M.cuts ↔ M.cuts.extremePoints ℝ ⊆ M.program) ∧
      ∀ p : Triple, 0 ≤ p →
        IsLeast (cost p '' M.cuts) (M.cutMinimum p) ∧
        (M.lowerCost p = ENNReal.ofReal (M.cutMinimum p) ↔
          (M.face p ∩ M.program).Nonempty) ∧
        ((M.face p ∩ M.program).Nonempty →
          Tendsto (M.normalizedCost p) atTop (𝓝 (ENNReal.ofReal (M.cutMinimum p)))) ∧
        (¬ (M.face p ∩ M.program).Nonempty →
          ENNReal.ofReal (M.cutMinimum p) < M.lowerCost p)

/-- Corollary 3.1, pp. 11–12. For a nonsingular Gaussian pair, the largest
rational eigenspace determines the program and all attainable minimal cuts.
The last two conclusions both require a special maximizer. Only the mean
square conclusion there requires d at most two. -/
def corollary_3_1_goal : Prop :=
    ∀ (m : ℕ) (μ : Measure (Vec m × Vec m)) (Γ : End ℝ (Vec m)),
      IsGaussian μ → μ.support = Set.univ →
      Function.Bijective Γ → Function.Bijective (Γ - (LinearMap.id : End ℝ (Vec m))) →
      let M := spectralModel μ Γ
      let d := maxMultiplicity Γ
      (∀ S : Finset Sensor, M.cutRank S = if 2 ≤ S.card then m else 0) ∧
      M.program = {a ∈ M.cuts | (m : ℝ) + d ≤ ∑ i, a i} ∧
      M.minimal = {a | ∃ u ∈ Set.Icc (0 : ℝ) (halfDimension m),
        ∃ perm : Equiv.Perm Sensor, a = permutedBudget m u perm} ∧
      (∀ u ∈ Set.Icc (0 : ℝ) (halfDimension m), ∀ perm : Equiv.Perm Sensor,
        (permutedBudget m u perm ∈ M.full M.MSE ↔ u ≤ (m : ℝ) - d) ∧
        (permutedBudget m u perm ∈ M.sequential M.MSE ↔ u ≤ (m : ℝ) - d)) ∧
      (M.full M.MSE = M.cuts ↔ 2 * d ≤ m) ∧
      (m < 2 * d → ENNReal.ofReal (sumBenchmark m) < M.lowerCost (fun _i => 1)) ∧
      (SpecialMax Γ → d ≤ 2 →
        M.full M.MSE = M.sequential M.MSE ∧ M.sequential M.MSE = M.program) ∧
      (SpecialMax Γ →
        M.full M.AlmostSure = M.sequential M.AlmostSure ∧
        M.sequential M.AlmostSure = M.program)

end ThreeSensors
