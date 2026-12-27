module

public import Solution.WordBound
public import Solution.GridLists
public import Solution.PairBound

/-! The actual decoder resolves the exact target of any controlled
perturbation up to vanishing normalized conditional entropy. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module MeasureTheory Real Filter
open scoped Topology
namespace ThreeSensors.Asymp.Setting
variable {M : Model} {a : Triple} (P : Setting M a) {U : Sample P.W}

def penalty (K : ℝ) (i : Stage) (x : M.X) (ω : M.Trial) :=
  (2*K/(width i / (2:ℝ)^P.b i))^2 * M.error (P.c i) (M.move x ω)^2

theorem penalty_bound {K : ℝ} (i : Stage) (x : M.X) (ω : M.Trial)
    (h : P.penalty K i x ω < 1) :
    2*K * M.error (P.c i) (M.move x ω) < width i / (2:ℝ)^P.b i := by
  unfold penalty at h
  rw [← mul_pow,div_mul_eq_mul_div] at h
  have hw := width_pos i
  exact (div_lt_one (by positivity)).mp (by nlinarith)

theorem penalty_integral {ε : ℝ} (C : M.Centers ε) (K : ℝ) (i : Stage) (x : M.X)
    (hx : ‖x‖ ≤ C.δ) :
    IntegralBound C.ρ (P.penalty K i x) ((2*K/width i)^2) := by
  have he := C.mse_move hx (P.meets i)
  refine ⟨he.1.const_mul _,?_⟩
  unfold penalty
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left he.2 (sq_nonneg _)).trans_eq
  rw [show -2*P.b i = -(P.b i * ↑(2:ℕ)) by push_cast; ring,rpow_neg (by norm_num),
    rpow_mul_natCast (by norm_num),div_div_eq_mul_div]
  have := width_pos i
  field_simp

theorem decode {x : ∀ i, U.I i → M.X} (hx : P.toScale.Controlled x) :
    (Label.ker (fun i t => M.F (x i t))).h (P.words x Finset.univ) = 0 := by
  let := P.valid.prob
  refine le_antisymm (P.label_bound _ _ ?_) (Label.nonneg _ _)
  intro ε he he' C
  obtain ⟨B,hB⟩ := U.bound
  obtain ⟨K,hK,h⟩ := (hx.map M.F).approx
  have ht : Tendsto (fun i => P.slack (finrank ℝ (Vec M.s)) i / P.unit i +
      log 2 / P.unit i + (2*K/width i)^2 * B) along (𝓝 0) := by
    simpa using! ((P.slack_limit (finrank ℝ (Vec M.s))).add
      ((tendsto_const_nhds (x := log 2)).div_atTop P.unit_top)).add
      (((tendsto_const_nhds (x := 2*K)).div_atTop width_top).pow 2 |>.mul_const B)
  filter_upwards [hx.tiny C.pos,h,ht.eventually_le_const he] with i hr hi ht'
  have hp := IntegralBound.avg (f := fun t => P.penalty K i (x i t))
    (fun t => P.penalty_integral C K i _ (hr t))
  have hc : 0 ≤ log (Fintype.card (U.I i)) := log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hb := (IntegralBound.const C.mass_le_one
    (add_nonneg (P.slack_nonneg (finrank ℝ (Vec M.s)) i) log_two_pos.le)).add (hp.right hc)
  refine (integral_mono ((((Label.ker (fun i t => M.F (x i t))).val
    (P.words x Finset.univ)).finite i).mono_measure C.le_law) hb.finite ?_).trans
      (hb.le.trans ?_)
  · intro ω
    refine hi _ (fun t => P.penalty K i (x i t) ω) (fun t =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
    intro t u htu ht hu
    have hl := Model.same_words_bound ((P.words_all x i ω t u).mp htu)
    exact (mul_le_mul_of_nonneg_left hl hK.le).trans (by
      linarith only [P.penalty_bound i _ _ ht,P.penalty_bound i _ _ hu])
  · have hl := mul_le_mul_of_nonneg_right ht' (P.unit_pos i).le
    simp only [add_mul,div_mul_cancel₀ _ (P.unit_pos i).ne'] at hl
    linarith! only [hl,mul_le_mul_of_nonneg_left (hB i) (sq_nonneg (2*K/width i))]

end ThreeSensors.Asymp.Setting
