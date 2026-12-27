module

public import Solution.Gaussian
public import Solution.Graph

/-! Independent Gaussian residuals for arbitrary linear side information. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module
namespace ThreeSensors.Gaussian

section Algebra
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]

theorem regression_map (B : LinearMap.BilinForm ℝ (Dual ℝ E))
    (hB : ∀ L, L ≠ 0 → 0 < B L L)
    (f : E →ₗ[ℝ] F) (hf : Function.Surjective f) :
    ∃ J : F →ₗ[ℝ] E, (∀ y, f (J y) = y) ∧
      ∀ (g : Dual ℝ E) (k : Dual ℝ F),
        B (g.comp (LinearMap.id - J.comp f)) (k.comp f) = 0 := by
  let C : Dual ℝ E →ₗ[ℝ] Dual ℝ (Dual ℝ F) := B.compl₂ f.dualMap
  let D := C.comp f.dualMap
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero _).mpr fun k hk => ?_
    by_contra h
    have hne := (LinearMap.dualMap_injective_of_surjective hf).ne h
    rw [map_zero] at hne
    exact (hB _ hne).ne' (DFunLike.congr_fun hk k)
  let e := LinearEquiv.ofInjectiveOfFinrankEq D hinj Subspace.dual_finrank_eq.symm
  let P := e.symm.toLinearMap.comp C
  let J : F →ₗ[ℝ] E := (evalEquiv ℝ E).symm.toLinearMap.comp
    (P.dualMap.comp (Dual.eval ℝ F))
  have hJ (g : Dual ℝ E) (y : F) : g (J y) = P g y := by
    change (evalEquiv ℝ E (J y)) g = _
    exact DFunLike.congr_fun ((evalEquiv ℝ E).apply_symm_apply _) g
  have hP (k : Dual ℝ F) : P (f.dualMap k) = k := e.symm_apply_apply k
  refine ⟨J,fun y => (evalEquiv ℝ F).injective ?_,fun g k => ?_⟩
  · apply LinearMap.ext
    intro k
    exact (hJ (f.dualMap k) y).trans (DFunLike.congr_fun (hP k) y)
  · have he : g.comp (LinearMap.id - J.comp f) = g - f.dualMap (P g) := by
      ext x
      change g (x - J (f x)) = g x - P g (f x)
      rw [map_sub,hJ]
    have hC : C (f.dualMap (P g)) = C g := e.apply_symm_apply (C g)
    rw [he,map_sub,LinearMap.sub_apply]
    exact sub_eq_zero.mpr (DFunLike.congr_fun hC.symm k)

end Algebra

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G]

/-- The regression map extends to redundant observation coordinates. -/
theorem regression (hs : μ.support = Set.univ) (f : E →ₗ[ℝ] F) :
    ∃ J : F →ₗ[ℝ] E, let R := LinearMap.id - J.comp f
      LinearMap.range R = LinearMap.ker f ∧ IndepFun R f μ := by
  let b : Dual ℝ E ≃ₗ[ℝ] StrongDual ℝ E := LinearMap.toContinuousLinearMap
  let B := (covarianceBilinDual μ).toBilinForm.comp b.toLinearMap b.toLinearMap
  have hB (L : Dual ℝ E) (hL : L ≠ 0) : 0 < B L L :=
    positive_covariance hs (b.map_ne_zero_iff.mpr hL)
  let g := f.rangeRestrict
  obtain ⟨J,hJ,h0⟩ := regression_map B hB g (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  obtain ⟨p,hp⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  let R := LinearMap.id - J.comp g
  have he : (J.comp p).comp f = J.comp g := by
    ext x
    exact congrArg J (DFunLike.congr_fun hp (g x))
  refine ⟨J.comp p,?_⟩
  dsimp only
  rw [he]
  constructor
  · ext x
    rw [LinearMap.mem_ker]
    constructor
    · rintro ⟨y,rfl⟩
      change f (y - J (g y)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (congrArg Subtype.val (hJ (g y))).symm
    · intro h
      have hg : g x = 0 := Subtype.ext h
      exact ⟨x,by change x - J (g x) = x; rw [hg,map_zero,sub_zero]⟩
  · have h : HasGaussianLaw (fun x => (R x,f x)) μ :=
      ⟨(R.prod f).continuous_of_finiteDimensional.measurable.aemeasurable,gaussian_linear (R.prod f)⟩
    apply h.indepFun_of_covariance_strongDual
    intro L K
    let l := L.toLinearMap
    let k := K.toLinearMap.comp f.range.subtype
    exact (covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id
      (b (l.comp R)) (b (k.comp g))).symm.trans (h0 l k)

/-- Given the value of f, the target is a fixed linear prediction plus
a Gaussian independent of that value, with exactly the target variation support. -/
theorem residual (hs : μ.support = Set.univ) (f : E →ₗ[ℝ] F) (T : E →ₗ[ℝ] G) :
    ∃ (L : F →ₗ[ℝ] G) (R : E →ₗ[ℝ] G),
      (∀ x, T x = L (f x) + R x) ∧ IsGaussian (μ.map R) ∧
      (μ.map R).support = ((LinearMap.ker f).map T : Set G) ∧
      μ.map (fun x => (R x,f x)) = (μ.map R).prod (μ.map f) := by
  obtain ⟨J,hJ⟩ := regression hs f
  let p := LinearMap.id - J.comp f
  let R := T.comp p
  have hi : IndepFun R f μ :=
    hJ.2.comp T.continuous_of_finiteDimensional.measurable measurable_id
  refine ⟨T.comp J,R,?_,gaussian_linear _,?_,hi.map_prod_eq_prod_map_map
    R.continuous_of_finiteDimensional.measurable.aemeasurable
    f.continuous_of_finiteDimensional.measurable.aemeasurable⟩
  · intro x
    change T x = T (J (f x)) + T (x - J (f x))
    rw [map_sub,add_sub_cancel]
  · rw [support_linear R hs,LinearMap.range_comp,hJ.1]

end ThreeSensors.Gaussian

namespace ThreeSensors.Model
variable (M : Model)

/-- Retain the outside readings and put zeros on the cut. -/
def outside (S : Finset Sensor) : M.X →ₗ[ℝ] Readings M.m :=
  LinearMap.pi fun i => if i ∈ S then 0 else M.reading i

theorem ker_outside (S : Finset Sensor) : LinearMap.ker (M.outside S) = M.variations S := by
  ext x
  rw [LinearMap.mem_ker,M.mem_variations_iff,funext_iff]
  constructor
  · intro h i hi
    simpa [outside,hi] using! h i
  · intro h i
    by_cases hi : i ∈ S
    · simp [outside,hi]
    · simpa [outside,hi] using (show M.reading i x = 0 from h i hi)

variable {M}
theorem Valid.cut_residual (h : M.Valid) (S : Finset Sensor) :
    ∃ (L : Readings M.m →ₗ[ℝ] Vec M.s) (R : M.X →ₗ[ℝ] Vec M.s),
      (∀ x, M.F x = L (M.outside S x) + R x) ∧ IsGaussian (M.μ.map R) ∧
      (M.μ.map R).support = ((M.variations S).map M.F : Set (Vec M.s)) ∧
      (∫ x, x ∂M.μ.map R) = 0 ∧
      M.μ.map (fun x => (R x,M.outside S x)) = (M.μ.map R).prod (M.μ.map (M.outside S)) := by
  let := h.1
  obtain ⟨L,R,he,hg,hs,hi⟩ := Gaussian.residual h.2.1 (M.outside S) M.F
  rw [M.ker_outside] at hs
  exact ⟨L,R,he,hg,hs,gaussian_linear_centered h.2.2.2.1 R,hi⟩

end ThreeSensors.Model
