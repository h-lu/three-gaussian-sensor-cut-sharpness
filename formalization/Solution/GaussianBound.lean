module

public import Solution.Density

/-! A uniform exponential moment bound for squared distance to any point.
Only dimensions in the support contribute to the precision exponent. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Module Real
open scoped NNReal ENNReal

namespace ThreeSensors.Gaussian

def scalarTest (t z x : ℝ) := t * exp (-(t^2) * (x-z)^2)

theorem scalarTest_pos {t : ℝ} (ht : 0 < t) (z x : ℝ) : 0 < scalarTest t z x := by
  unfold scalarTest
  positivity

theorem scalarTest_le {t : ℝ} (ht : 0 ≤ t) (z x : ℝ) : scalarTest t z x ≤ t :=
  mul_le_of_le_one_right ht (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)))

theorem scalarTest_bound (c : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    (∫ x, scalarTest t z x ∂gaussianReal c v) ≤
      (√(2 * π * v))⁻¹ * √π := by
  let K := (√(2 * π * v))⁻¹
  have hb : Integrable (fun x => K * scalarTest t z x) volume :=
    (((integrable_exp_neg_mul_sq (sq_pos_of_pos ht)).comp_sub_right z).const_mul t).const_mul K
  have he : (∫ x, K * scalarTest t z x) = K * √π := by
    unfold scalarTest
    rw [integral_const_mul,integral_const_mul,integral_sub_right_eq_self
      (fun x : ℝ => exp (-(t^2)*x^2)) z,integral_gaussian,Real.sqrt_div pi_pos.le,
      Real.sqrt_sq ht.le,mul_div_cancel₀ _ ht.ne']
  have hi (x : ℝ) : gaussianPDFReal c v x ≤ K := by
    rw [gaussianPDFReal_def]
    refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  have hle (x : ℝ) : gaussianPDFReal c v x • scalarTest t z x ≤ K * scalarTest t z x :=
    mul_le_mul_of_nonneg_right (hi x) (scalarTest_pos ht _ _).le
  rw [integral_gaussianReal_eq_integral_smul hv]
  apply le_trans _ he.le
  refine integral_mono (hb.mono' ?_ ?_) hb hle
  · exact ((measurable_gaussianPDFReal c v).smul
      (show Measurable (scalarTest t z) by unfold scalarTest; fun_prop)).aestronglyMeasurable
  · apply ae_of_all
    intro x
    rw [smul_eq_mul,Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
      (scalarTest_pos ht _ _).le)]
    exact hle x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

/-- Extend the independent coordinates from a specified support to the entire
target space, so estimates outside the support are also covered. -/
theorem diagonal_support (V : Submodule ℝ E) (hs : μ.support = (V : Set E)) :
    ∃ (n : ℕ) (L : E →ₗ[ℝ] (Fin n → ℝ)) (c : Fin n → ℝ) (v : Fin n → ℝ≥0),
      n = finrank ℝ V ∧ (∀ i, v i ≠ 0) ∧ μ.map L = Measure.pi fun i => gaussianReal (c i) (v i) := by
  obtain ⟨ν,⟨hg,hν,_,_,h⟩,_⟩ := restrict_gaussian V hs
  obtain ⟨n,e,c,v,hv,he⟩ := diagonal hν
  obtain ⟨p,hp⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  let L := e.toLinearMap.comp p
  refine ⟨n,L,c,v,?_,hv,?_⟩
  · simpa [finrank_pi] using e.finrank_eq.symm
  · rw [← h,Measure.map_map L.continuous_of_finiteDimensional.measurable
      V.subtype.continuous_of_finiteDimensional.measurable,
      show L ∘ V.subtype = e from funext fun x => congrArg e (DFunLike.congr_fun hp x)]
    exact he

def test (n : ℕ) (A b e : ℝ) := exp (n * (log 2 * b) - A * ((2 : ℝ)^b)^2 * e^2)

theorem test_pos (n : ℕ) (A b e : ℝ) : 0 < test n A b e := exp_pos _

theorem test_le (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (b e : ℝ) :
    test n A b e ≤ exp (n * (log 2 * b)) :=
  exp_le_exp.mpr (sub_le_self _ (by positivity))

@[fun_prop] theorem measurable_test (n : ℕ) (A b : ℝ) : Measurable (test n A b) := by
  unfold test
  fun_prop

theorem integrable_test {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (b : ℝ) :
    Integrable (fun x => test n A b (f x)) P :=
  Integrable.of_bound ((measurable_test _ _ _).comp hf).aestronglyMeasurable _
    (.of_forall fun _ => by rw [Real.norm_of_nonneg (test_pos _ _ _ _).le]; exact test_le n hA b _)

omit [MeasurableSpace E] [BorelSpace E] in
theorem test_product_le {n : ℕ} (L : E →ₗ[ℝ] (Fin n → ℝ)) (b : ℝ) (z x : E) :
    test n (n * ‖L.toContinuousLinearMap‖^2) b ‖x-z‖ ≤
      ∏ i, scalarTest ((2 : ℝ)^b) (L z i) (L x i) := by
  let K := ‖L.toContinuousLinearMap‖
  have hi (i : Fin n) : (L x i - L z i)^2 ≤ K^2 * ‖x-z‖^2 := by
    rw [← mul_pow,← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [← Pi.sub_apply,← map_sub]
    exact (norm_le_pi_norm _ _).trans (L.toContinuousLinearMap.le_opNorm _)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  unfold scalarTest test
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← Real.exp_sum,← Finset.mul_sum]
  conv_rhs =>
    lhs
    rw [Real.rpow_def_of_pos (by norm_num),← Real.exp_nat_mul]
  rw [← exp_add]
  apply exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left he (sq_nonneg ((2 : ℝ)^b))
  unfold K at this
  linarith

theorem test_bound (V : Submodule ℝ E) (hs : μ.support = (V : Set E)) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (b : ℝ) (z : E),
      (∫ x, test (finrank ℝ V) A b ‖x-z‖ ∂μ) ≤ C := by
  obtain ⟨n,L,c,v,hd,hv,hL⟩ := diagonal_support V hs
  let A := n * ‖L.toContinuousLinearMap‖^2
  have hA : 0 ≤ A := by unfold A; positivity
  let K i := (√(2 * π * v i))⁻¹ * √π
  refine ⟨A,∏ i, K i,hA,Finset.prod_nonneg fun _ _ => by unfold K; positivity,fun b z => ?_⟩
  let t := (2 : ℝ)^b
  let H (x : Fin n → ℝ) := ∏ i, scalarTest t (L z i) (x i)
  have ht : 0 < t := by unfold t; positivity
  have hm : Measurable H := by unfold H scalarTest; fun_prop
  have hi : Integrable H (μ.map L) := by
    rw [hL]
    refine Integrable.fintype_prod (f := fun i => scalarTest t (L z i)) fun i =>
      Integrable.of_bound (by unfold scalarTest; fun_prop) t (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (scalarTest_pos ht _ _).le]
    exact scalarTest_le ht.le _ _
  have hml := L.continuous_of_finiteDimensional.measurable
  rw [← hd]
  refine (integral_mono (integrable_test (by fun_prop) _ hA b)
    (hi.comp_measurable hml) (test_product_le L b z)).trans ?_
  rw [Function.comp_def,← integral_map hml.aemeasurable hm.aestronglyMeasurable,hL]
  unfold H
  rw [integral_fintype_prod_eq_prod (fun i => scalarTest t (L z i))]
  exact Finset.prod_le_prod₀ (fun i _ => integral_nonneg fun _ => (scalarTest_pos ht _ _).le)
    (fun i _ => scalarTest_bound _ (hv i) ht _)

end ThreeSensors.Gaussian
