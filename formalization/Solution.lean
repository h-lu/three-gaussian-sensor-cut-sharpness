module

public import Statement
public import Solution.SpectralResult
public import Solution.Minimal
public import Solution.Algebraic

/-! Principal statements with their original audited types. -/
public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory InformationTheory Filter Asymptotics Module
open scoped unitInterval ENNReal Topology

namespace ThreeSensors


/-- Theorem 2.4, p. 7. The program is sufficient everywhere and necessary on
minimal cuts and at zero or full local budgets. The constructive conclusions
use deterministic local codes and pointwise error throughout the support. -/
theorem theorem_2_4 :
    ∀ M : Model, M.Valid →
      M.program ⊆ M.full M.MSE ∧
      M.full M.MSE ⊆ M.sequential M.MSE ∧
      M.sequential M.MSE ⊆ M.cuts ∧
      M.sequential M.MSE ∩ M.minimal = M.program ∩ M.minimal ∧
      (∀ a ∈ M.sequential M.MSE,
        (∃ i, a i = 0 ∨ (M.m i : ℝ) ≤ a i) → a ∈ M.program) ∧
      (∀ a ∈ M.program, a ∈ M.full M.Uniform) ∧
      (M.AlgebraicGraph → ∀ a ∈ M.program, M.BoundedOverhead a) :=
  fun M h => ⟨h.program_mse, M.full_subset_sequential M.MSE,
    h.sequential_subset_cuts, h.minimal_eq, fun _ ha => h.boundary_program ha,
    fun _ ha => h.program_uniform ha, h.algebraic_overhead⟩

/-- Corollary 2.5, p. 7. The vertex test and the price test, including zero prices.
In the equality case the full limit has the specified value. -/
theorem corollary_2_5 :
    ∀ M : Model, M.Valid →
      (M.full M.MSE = M.cuts ↔ M.cuts.extremePoints ℝ ⊆ M.program) ∧
      ∀ p : Triple, 0 ≤ p →
        IsLeast (cost p '' M.cuts) (M.cutMinimum p) ∧
        (M.lowerCost p = ENNReal.ofReal (M.cutMinimum p) ↔
          (M.face p ∩ M.program).Nonempty) ∧
        ((M.face p ∩ M.program).Nonempty →
          Tendsto (M.normalizedCost p) atTop (𝓝 (ENNReal.ofReal (M.cutMinimum p)))) ∧
        (¬ (M.face p ∩ M.program).Nonempty →
          ENNReal.ofReal (M.cutMinimum p) < M.lowerCost p) :=
  fun M h => ⟨h.vertex_iff,fun _ hp =>
    ⟨M.least_cutMinimum hp,h.price_iff hp,h.face_limit hp,h.price_gap hp⟩⟩

/-- Corollary 3.1, pp. 11–12. For a nonsingular Gaussian pair, the largest
rational eigenspace determines the program and all attainable minimal cuts.
The last two conclusions both require a special maximizer. Only the mean
square conclusion there requires d at most two. -/
theorem corollary_3_1 :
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
        M.sequential M.AlmostSure = M.program) :=
  Spectral.result

end ThreeSensors
