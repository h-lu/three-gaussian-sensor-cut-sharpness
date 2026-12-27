module

public import Solution.Support
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Moments.CovarianceBilinDual
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Covariance coordinates on a finite-dimensional Gaussian support.
There is no inner product assumption on the original reading norm. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module
open scoped NNReal ENNReal
namespace ThreeSensors.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

omit [FiniteDimensional ℝ E] in
theorem variance_ne_zero (hs : μ.support = Set.univ) {L : StrongDual ℝ E} (hL : L ≠ 0) :
    (Var[⇑L; μ]).toNNReal ≠ 0 := by
  let c := ∫ x, L x ∂μ
  intro h
  have he : μ.map L = Measure.dirac c := by
    rw [IsGaussian.map_eq_gaussianReal,h,gaussianReal_zero_var]
  have h' : ∀ᵐ x ∂μ, L x = c := by
    apply (ae_map_iff L.measurable.aemeasurable
      (measurableSet_eq_fun measurable_id' measurable_const)).mp
    rw [he]
    simp
  have h'' : μ.support ⊆ {x | L x = c} :=
    Measure.support_subset_of_isClosed (isClosed_eq L.continuous continuous_const) h'
  rw [hs] at h''
  have hz : L 0 = c := h'' (Set.mem_univ 0)
  rw [map_zero] at hz
  exact hL (ContinuousLinearMap.ext fun x => (show L x = c from h'' (Set.mem_univ x)).trans hz.symm)

theorem positive_covariance (hs : μ.support = Set.univ) {L : StrongDual ℝ E} (hL : L ≠ 0) :
    0 < covarianceBilinDual μ L L := by
  rw [covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id]
  exact Real.toNNReal_pos.mp (pos_iff_ne_zero.mpr (variance_ne_zero hs hL))

theorem dim_dual (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : finrank ℝ (StrongDual ℝ E) = finrank ℝ E :=
  (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq.symm.trans
    Subspace.dual_finrank_eq

def dualCoords (b : Basis (Fin (finrank ℝ (StrongDual ℝ E))) ℝ (StrongDual ℝ E)) :
    E ≃ₗ[ℝ] (Fin (finrank ℝ (StrongDual ℝ E)) → ℝ) := by
  let f := LinearMap.pi fun i => (b i).toLinearMap
  refine LinearEquiv.ofInjectiveOfFinrankEq f ?_ ?_
  · refine (injective_iff_map_eq_zero _).mpr fun x hx =>
      SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun L => ?_
    rw [← b.sum_repr L,sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have he : b i x = 0 := congrFun hx i
    simp [he]
  · rw [finrank_pi,Fintype.card_fin,dim_dual]

/-- In these coordinates the Gaussian is a product of nondegenerate
one-dimensional laws, including the empty product for a zero space. -/
theorem diagonal (hs : μ.support = Set.univ) :
    ∃ (n : ℕ) (e : E ≃ₗ[ℝ] (Fin n → ℝ)) (c : Fin n → ℝ) (v : Fin n → ℝ≥0),
      (∀ i, v i ≠ 0) ∧ μ.map e = Measure.pi fun i => gaussianReal (c i) (v i) := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (B := (covarianceBilinDual μ).toBilinForm) ⟨covarianceBilinDual_comm⟩
  let f := fun i => ⇑(b i)
  let e := dualCoords b
  have hg : HasGaussianLaw (fun x i => f i x) μ :=
    ⟨e.continuous_of_finiteDimensional.measurable.aemeasurable,gaussian_linear e.toLinearMap⟩
  have hi : iIndepFun f μ := by
    refine hg.iIndepFun_of_covariance_eq_zero fun i j hij => ?_
    change cov[⇑(b i),⇑(b j); μ] = 0
    rw [← covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id]
    exact hb hij
  have he := (iIndepFun_iff_map_fun_eq_pi_map fun i =>
    (b i).measurable.aemeasurable).mp hi
  refine ⟨_,e,fun i => ∫ x, b i x ∂μ,fun i => (Var[⇑(b i);μ]).toNNReal,
    fun i => variance_ne_zero hs (b.ne_zero i),he.trans ?_⟩
  exact congrArg Measure.pi (funext fun i => IsGaussian.map_eq_gaussianReal (b i))

end ThreeSensors.Gaussian
