module

public import Solution.GaussianBound
public import Solution.Kraft

/-! A conditional coding bound by an exponential test.
The posterior on any message cell is allowed to be singular. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory InformationTheory ProbabilityTheory Real

namespace ThreeSensors

theorem avg_le_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {C : ℝ}
    (hf : Integrable f μ) (h : ∀ x, f x ≤ C) : (∫ x, f x ∂μ) ≤ C := by
  simpa using integral_mono hf (integrable_const C) h

namespace Gaussian
variable {Ω Ξ E Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {R : Ω → E} {V : Ω → Y} {A C : ℝ} {n : ℕ}

theorem test_independent (hR : Measurable R) (hV : Measurable V)
    (hi : μ.map (fun x => (R x,V x)) = (μ.map R).prod (μ.map V))
    (hA : 0 ≤ A) (ht : ∀ b z, (∫ x, test n A b ‖x-z‖ ∂μ.map R) ≤ C)
    {Z : Y × Ξ → E} (hZ : Measurable Z) (b : ℝ) :
    (∫ ω, test n A b ‖R ω.1 - Z (V ω.1,ω.2)‖ ∂μ.prod ν) ≤ C := by
  have : IsProbabilityMeasure (μ.map R) := ⟨by simp [Measure.map_apply hR]⟩
  have : IsProbabilityMeasure (μ.map V) := ⟨by simp [Measure.map_apply hV]⟩
  have hm : Measurable (fun ω : Ω × Ξ => ((R ω.1,V ω.1),ω.2)) :=
    ((hR.comp measurable_fst).prodMk (hV.comp measurable_fst)).prodMk measurable_snd
  have he : (μ.prod ν).map (fun ω => ((R ω.1,V ω.1),ω.2)) =
      ((μ.map R).prod (μ.map V)).prod ν := by
    have h := Measure.map_prod_map μ ν (hR.prodMk hV) measurable_id
    rw [hi,Measure.map_id] at h
    exact h.symm
  let f (x : (E × Y) × Ξ) := test n A b ‖x.1.1 - Z (x.1.2,x.2)‖
  have hf : Measurable f := by unfold f; fun_prop
  have hfi : Integrable f (((μ.map R).prod (μ.map V)).prod ν) :=
    integrable_test (by fun_prop) n hA b
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,he,integral_prod_symm f hfi]
  apply avg_le_const hfi.integral_prod_right
  intro u
  have hfu : Integrable (fun x => f (x,u)) ((μ.map R).prod (μ.map V)) :=
    integrable_test (by fun_prop) n hA b
  rw [integral_prod_symm _ hfu]
  exact avg_le_const hfu.integral_prod_right (fun y => ht b (Z (y,u)))

end Gaussian

open Gaussian

/-- Conditional version of the Kraft inequality with a squared-error penalty.
The auxiliary variable determining each candidate reconstruction can include
all side observations and private randomness. -/
theorem entropy_bound {Ω : Type*} {ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    [Fintype ι] {w : Ω → ι → Word} {B : ι → Set Word}
    (hB : ∀ i, IsPrefixFree (B i)) (hB' : ∀ i, [] ∉ B i)
    (hw : ∀ x i, w x i ∈ B i) (hm : Measurable w)
    (hL : Integrable (fun x => tupleLength (w x)) μ)
    {n : ℕ} {A C b : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    {e : Ω → ℝ} (he : Measurable e) (hi : Integrable (fun x => e x ^ 2) μ)
    (hb : (∫ x, e x ^ 2 ∂μ) ≤ (2 : ℝ) ^ (-2*b))
    (ht : ∀ a, (∫ x in {x | w x = a}, test n A b (e x) ∂μ) ≤ C) :
    (n : ℝ) * b ≤ (∫ x, tupleLength (w x) ∂μ) + (A+C) / log 2 := by
  let q (a : ι → Word) := exp (-log 2 * tupleLength a)
  let f (x : Ω) := q (w x) * test n A b (e x)
  have hq (a) : 0 ≤ q a := (exp_pos _).le
  have hf : Integrable f μ := by
    apply (integrable_test he n hA b).mono'
    · exact (((measurable_of_countable q).comp hm).mul
        ((measurable_test n A b).comp he)).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      rw [Real.norm_of_nonneg (show 0 ≤ f x from mul_nonneg (hq _) (test_pos _ _ _ _).le)]
      exact mul_le_of_le_one_left (test_pos _ _ _ _).le (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr log_two_pos.le) (tupleLength_nonneg _)))
  have hw' (a) : MeasurableSet {x | w x = a} := hm (measurableSet_singleton a)
  have hl : (∫ x, f x ∂μ) ≤ C := by
    apply integral_chosen_le (q := q) hC hw' _ hf
    · intro a
      have hcon : (∫ x in {x | w x = a}, f x ∂μ) =
          ∫ x in {x | w x = a}, q a * test n A b (e x) ∂μ := by
        apply setIntegral_congr_fun (hw' a)
        intro x hx
        unfold f
        rw [show w x = a from hx]
      rw [hcon,integral_const_mul,mul_comm C]
      exact mul_le_mul_of_nonneg_left (ht a) (hq a)
    · intro s hs
      apply tuple_kraft hB hB'
      intro a ha
      obtain ⟨x,rfl⟩ := hs a ha
      exact hw x
  let T := A * ((2 : ℝ)^b)^2
  have hT : 0 ≤ T := by unfold T; positivity
  have ht : T * (∫ x, e x ^ 2 ∂μ) ≤ A := by
    refine (mul_le_mul_of_nonneg_left hb hT).trans_eq ?_
    unfold T
    rw [mul_assoc,← Real.rpow_mul_natCast (by norm_num),← Real.rpow_add (by norm_num)]
    norm_num [mul_comm,neg_mul]
  have hfi := ((hL.const_mul (-log 2)).add
    ((integrable_const ((n : ℝ)*(log 2*b))).sub (hi.const_mul T))).add (integrable_const 1)
  have hle := integral_mono hfi hf (fun x => by
    unfold f q test
    rw [← Real.exp_add]
    exact add_one_le_exp _)
  rw [integral_add' ((hL.const_mul _).add ((integrable_const _).sub (hi.const_mul _)))
      (integrable_const _),integral_add' (hL.const_mul _) ((integrable_const _).sub (hi.const_mul _)),
      integral_sub' (integrable_const _) (hi.const_mul _),integral_const_mul (-log 2),integral_const_mul T]
    at hle
  simp only [integral_const,probReal_univ,one_smul] at hle
  rw [← sub_le_iff_le_add',le_div_iff₀ log_two_pos]
  linarith

end ThreeSensors
