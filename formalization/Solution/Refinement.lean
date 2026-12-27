module

public import Solution.Quantizer
public import Solution.RationalConvex

/-! A refinement word reduces the diameter of a target cell. Both
precisions are fixed before observing the single physical sample. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Module
namespace ThreeSensors.Model
variable {M : Model} {a : Triple}

def join (L R : M.Codes) : M.Codes := fun i => (L i).append (R i)

theorem report_join {L R : M.Codes} {x y : M.X} (h : M.report (join L R) x = M.report (join L R) y) :
    M.report L x = M.report L y ∧ M.report R x = M.report R y := by
  have hh (i) := ((L i).append_eq_iff (R i) _ _).mp (congrFun h i)
  exact ⟨funext fun i => (hh i).1,funext fun i => (hh i).2⟩

theorem length_join (L R : M.Codes) (i : Sensor) (x : Vec (M.m i)) :
    (((join L R i).send x).length : ℝ) = ((L i).send x).length + ((R i).send x).length := by
  simp [join,LocalCode.append]

def Accurate {s : ℕ} (S : ℝ) (v : Vec s) : Prop := ∀ j, |S * v j| ≤ 1

def refinable (M : Model) : Set Triple :=
  {a | 0 ≤ a ∧ ∃ C : ℝ, ∀ S : ℝ, 0 < S → ∀ b : ℝ, 0 ≤ b →
    ∃ L : M.Codes,
      (∀ x y, M.report L x = M.report L y → Accurate S (M.F x - M.F y) →
        Accurate (S * (2 : ℝ)^b) (M.F x - M.F y)) ∧
      ∀ i x, (((L i).send x).length : ℝ) ≤ a i * b + C}

theorem convex_refinable (M : Model) : Convex ℝ M.refinable := by
  rintro a ⟨ha,C,hC⟩ d ⟨hd,D,hD⟩ r t hr ht he
  refine ⟨fun i => add_nonneg (mul_nonneg hr (ha i)) (mul_nonneg ht (hd i)),
    C+D,fun S hS b hb => ?_⟩
  obtain ⟨L,hL,hL'⟩ := hC S hS (r*b) (mul_nonneg hr hb)
  obtain ⟨R,hR,hR'⟩ := hD (S * (2 : ℝ)^(r*b)) (by positivity) (t*b) (mul_nonneg ht hb)
  refine ⟨join L R,fun x y h hx => ?_,fun i x => ?_⟩
  · obtain ⟨hl,hr'⟩ := report_join h
    have hh := hR x y hr' (hL x y hl hx)
    rwa [mul_assoc,← Real.rpow_add (by norm_num),← add_mul,he,one_mul] at hh
  · rw [length_join,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    linarith only [hL' i x,hR' i x]

theorem Valid.overhead_of_refinable (h : M.Valid) (ha : a ∈ M.refinable) :
    M.BoundedOverhead a := by
  let := h.prob
  obtain ⟨ha,C,hC⟩ := ha
  let R := ∑ i, Real.sqrt (M.m i)
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt (‖M.F.toContinuousLinearMap‖ * R)
    (by norm_num : (1 : ℝ) < 2)
  choose L hl hd using fun i => Quantize.code (M.m i) g
  have initial (x y : M.X) (he : M.report L x = M.report L y) : Accurate 1 (M.F x - M.F y) := by
    have hx : ‖(2 : ℝ)^g • (x-y)‖ ≤ R := by
      rw [← Submodule.norm_coe]
      refine (pi_norm_le_iff_of_nonneg (by unfold R; positivity)).mpr fun i => ?_
      exact (hd i _ _ (congrFun he i)).trans
        (Finset.single_le_sum (f := fun j => Real.sqrt (M.m j))
          (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i))
    have hh : ‖(2 : ℝ)^g • (M.F x - M.F y)‖ ≤ (2 : ℝ)^g := by
      rw [← map_sub,← map_smul]
      exact (M.F.toContinuousLinearMap.le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans hg.le)
    rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hh
    intro j
    rw [one_mul]
    exact (PiLp.norm_apply_le _ j).trans
      ((mul_le_iff_le_one_right (by positivity : 0 < (2 : ℝ)^g)).mp hh)
  let t (i : Sensor) (ω : M.Trial) :=
    (M.m i : ℝ) * g + (M.m i + 1 : ℝ) * (‖ω.1‖ + 3) + C
  have ht (i : Sensor) : Integrable (t i) M.law :=
    ((integrable_const _).add
      (((h.2.2.1.norm.comp_fst seedLaw).add (integrable_const (3 : ℝ))).const_mul _)).add
        (integrable_const _)
  refine overhead_of_scaled_codes ha (Real.sqrt M.s) t ht (.of_forall fun n => ?_)
  obtain ⟨W,hW,hlW⟩ := hC 1 zero_lt_one n (Nat.cast_nonneg _)
  refine ⟨join L W,fun x y he => ?_,fun i ω => ?_⟩
  · obtain ⟨he₁,he₂⟩ := report_join he
    have hh := hW x y he₂ (initial _ _ he₁)
    rw [one_mul,Real.rpow_natCast] at hh
    have hu : ∀ j, |((2 : ℝ)^n • (M.F x-M.F y)) j| ≤ 1 := hh
    simpa using Quantize.norm_le hu
  · change (((join L W i).send (M.reading i ω.1)).length : ℝ) ≤ _
    rw [length_join]
    have hx : ‖M.reading i ω.1‖ ≤ ‖ω.1‖ := norm_le_pi_norm ω.1.val i
    unfold t
    nlinarith only [hl i (M.reading i ω.1),hlW i (M.reading i ω.1),
      mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ M.m i + 1)]

end ThreeSensors.Model
