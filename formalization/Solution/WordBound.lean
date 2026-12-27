module

public import Solution.OperationalLabels

/-! Passing from the common submeasure to the full center law for bounded
label entropies. The actual lengths need only have finite expectations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Real
open scoped Topology
namespace ThreeSensors.Asymp.Setting
variable {M : Model} {a : Triple} (P : Setting M a) {U : Sample P.W}

theorem label_limit (L K : Label U) : Tendsto (fun i =>
    (∫ ω : M.Trial, FD.h (L.rel i ω) (K.rel i ω) ∂M.law) / P.unit i) along (𝓝 (L.h K)) :=
  (L.val K).tendsto

theorem label_bound (L K : Label U) {y : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ C : M.Centers ε, ∀ᶠ i in along,
      (∫ ω : M.Trial, FD.h (L.rel i ω) (K.rel i ω) ∂C.ρ) ≤ (y + ε) * P.unit i) :
    L.h K ≤ y := by
  let := P.valid.prob
  obtain ⟨B,hB⟩ := U.bound
  have ht : Tendsto (fun ε : ℝ => y + ε + ε * B) (𝓝[>] 0) (𝓝 y) := by
    simpa using (show Continuous (fun ε : ℝ => y + ε + ε * B) by
      fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with ε he he'
  obtain ⟨C⟩ := P.valid.centers he he'
  apply le_of_tendsto (P.label_limit L K)
  filter_upwards [h ε he he' C] with i hi
  apply (div_le_iff₀ (P.unit_pos i)).mpr
  have hh := C.bounded_integral (f := fun ω => FD.h (L.rel i ω) (K.rel i ω))
    (L.measurable K i) (B := B * P.unit i) ((show 0 ≤ log (Fintype.card (U.I i)) from log_nonneg (by exact_mod_cast Fintype.card_pos (α := U.I i))).trans
      (hB i))
    (fun _ => FD.h_nonneg _ _) (fun _ => (FD.h_le _ _).trans (hB i))
  linarith only [hh,hi]

theorem word_bound {x : ∀ i, U.I i → M.X} (hx : Tiny x) (j : Sensor) :
    (P.word x j).H ≤ a j := by
  let := P.valid.prob
  apply P.label_bound (P.word x j) ⊤
  intro ε he he' C
  filter_upwards [hx _ C.pos,P.upper j ε he] with i hi hu
  have ht : IntegralBound C.ρ (fun ω => FD.avg
      (fun t => M.bits (P.c i) j (M.move (x i t) ω))) (M.lengths (P.c i) j) :=
    IntegralBound.avg (f := fun t ω => M.bits (P.c i) j (M.move (x i t) ω)) (fun t =>
      ⟨(C.lengths_move (hi t) (P.finite i) j).1,(C.lengths_move (hi t) (P.finite i) j).2⟩)
  have hm : Integrable (fun ω : M.Trial => FD.h ((P.word x j).rel i ω) ⊤) M.law :=
    ((P.word x j).val ⊤).finite i
  apply le_trans (integral_mono (hm.mono_measure C.le_law) (ht.left log_two_pos.le).finite ?_)
  · refine (ht.left log_two_pos.le).le.trans ?_
    have := (div_le_iff₀ (P.pos i)).mp hu
    rw [Scale.unit]
    linarith [mul_le_mul_of_nonneg_left this log_two_pos.le]
  intro ω
  have he : (P.word x j).rel i ω =
      Setoid.ker (fun t => M.messages (P.c i) (M.move (x i t) ω) j) :=
    Setoid.ext (P.word_rel x j i ω)
  dsimp only
  rw [he,FD.h_top]
  exact FD.H_word ((P.c i).prefixFree j) ((P.c i).nonemptyWords j) (fun _ => (P.c i).send_mem j _)

theorem words_bound {x : ∀ i, U.I i → M.X} (hx : Tiny x) (S : Finset Sensor) (L : Label U) :
    (P.words x S).h L ≤ ∑ j ∈ S, a j :=
  Label.bundle_bound _ _ _ fun j _ => P.word_bound hx j

end ThreeSensors.Asymp.Setting
