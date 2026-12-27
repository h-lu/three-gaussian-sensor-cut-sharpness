module

public import Solution.Mesh

/-! Coordinate parametrizations with upper and lower Lipschitz estimates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def coordEquiv (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :
    Coords (finrank ℝ E) ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ (finrank_coords _)

omit [FiniteDimensional ℝ F] in
theorem upper_linear (f : E →ₗ[ℝ] F) : ∃ K : ℝ, 0 < K ∧ ∀ x, ‖f x‖ ≤ K * ‖x‖ :=
  ⟨‖f.toContinuousLinearMap‖ + 1, by positivity, fun x =>
    (f.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))⟩

omit [FiniteDimensional ℝ E] in
theorem lower_linear (f : E →ₗ[ℝ] F) (hi : Function.Injective f) :
    ∃ K : ℝ, 0 < K ∧ ∀ x, ‖x‖ ≤ K * ‖f x‖ := by
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨K,hK,h⟩ := upper_linear g
  exact ⟨K,hK,fun x => by
    have he : g (f x) = x := DFunLike.congr_fun hg x
    simpa only [he] using h (f x)⟩

omit [FiniteDimensional ℝ E] in
theorem section_linear (f : E →ₗ[ℝ] F) (hs : Function.Surjective f) :
    ∃ j : Coords (finrank ℝ F) →ₗ[ℝ] E, Function.Injective (f.comp j) := by
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨g.comp (coordEquiv F).toLinearMap,?_⟩
  rw [← LinearMap.comp_assoc,hg,LinearMap.id_comp]
  exact (coordEquiv F).injective
end ThreeSensors
