module

public import Solution.CrossLoss
public import Solution.Sequence

/-! Operational consequences of the crossing argument for both error criteria. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
open scoped Topology
namespace ThreeSensors.Model
variable {M : Model} {d : ℕ} {ε : ℝ}

theorem Cross.finite_bound (X : M.Cross d) (h : M.Valid) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ K : ℝ, ∀ᶠ b : ℝ in atTop, ∀ c : M.Policy, M.FiniteLengths c → M.MSE b c →
      (d ≤ 2 ∨ M.AlmostSure b c) →
      (1-2*ε) * ((M.s : ℝ)+d) * b ≤ (∑ i, M.lengths c i) + K := by
  let := h.prob
  obtain ⟨P⟩ := h.centers he (by linarith)
  obtain ⟨C⟩ := X.chart h
  have hK := C.pos
  have hP := P.pos
  let H := C.K * √(22/ε)
  have hH : 0 < H := by unfold H; positivity
  have hl : C.K < H := lt_mul_of_one_lt_right hK
    (by simpa only [Real.sqrt_one] using
          Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1)
            (show 1 < 22/ε from (one_lt_div he).mpr (by linarith)))
  obtain ⟨k,hk⟩ := Mesh.size hH (show 0 < P.δ/(3 * C.K) by positivity)
  let D := (1 - 2*ε) * ((M.s : ℝ) + d)
  have hD : 0 ≤ D := mul_nonneg (by linarith) (by positivity)
  refine ⟨(1+D*k) / log 2,?_⟩
  filter_upwards [hk] with b hb c hf hm hd
  obtain ⟨n,hn,hr,hlog⟩ := hb
  have hpow : 0 < (2:ℝ)^b := by positivity
  have hspace : C.K * (2:ℝ)^(-b) < H / (2:ℝ)^b := by
    rw [Real.rpow_neg (by norm_num),← div_eq_mul_inv]
    exact div_lt_div_of_pos_right hl hpow
  have heq : 22 * (C.K / (H / (2:ℝ)^b))^2 * (2:ℝ)^(-2*b) = ε := by
    rw [show -2*b = -(b*↑(2:ℕ)) by push_cast; ring,Real.rpow_neg (by norm_num),
      Real.rpow_mul_natCast (by norm_num),div_div_eq_mul_div,div_pow]
    unfold H
    rw [mul_pow C.K (√_),Real.sq_sqrt (by positivity)]
    field_simp
  have hl' := C.mesh_bound P hn (by positivity) hspace ((le_div_iff₀' (by positivity)).mp hr)
    heq.le hf hm hd
  have hm' := (mul_le_mul_of_nonneg_left hlog hD).trans hl'
  change D * b ≤ _
  apply le_of_mul_le_mul_right _ log_two_pos
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne']
  linarith

theorem Cross.sum_bound (X : M.Cross d) (h : M.Valid)
    {C : ℝ → M.Policy → Prop} (hc : ∀ b c, C b c → M.MSE b c ∧ (d ≤ 2 ∨ M.AlmostSure b c))
    {a : Triple} (ha : a ∈ M.sequential C) :
    (M.s : ℝ) + d ≤ ∑ i, a i := by
  obtain ⟨r,hu⟩ := sequential_iff_run.mp ha
  have ht : Tendsto (fun ε : ℝ => (1 - 2 * ε) * ((M.s : ℝ)+d)) (𝓝[>] 0)
      (𝓝 ((M.s : ℝ)+d)) := by
    simpa using (show Continuous (fun ε : ℝ => (1 - 2 * ε) * ((M.s : ℝ)+d)) by
      fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with ε he he'
  obtain ⟨K,hK⟩ := X.finite_bound h he he'
  apply r.sum_upper_const (K := K) (fun i _ => hu i)
  filter_upwards [r.tendsto.eventually hK] with n hn
  exact hn _ (r.finite n) (hc _ _ (r.meets n)).1 (hc _ _ (r.meets n)).2

theorem Cross.mse (X : M.Cross d) (h : M.Valid) (hd : d ≤ 2)
    {a : Triple} (ha : a ∈ M.sequential M.MSE) : (M.s : ℝ) + d ≤ ∑ i, a i :=
  X.sum_bound h (fun _ _ h => ⟨h,Or.inl hd⟩) ha

theorem Cross.almostSure (X : M.Cross d) (h : M.Valid)
    {a : Triple} (ha : a ∈ M.sequential M.AlmostSure) : (M.s : ℝ) + d ≤ ∑ i, a i := by
  let := h.prob
  exact X.sum_bound h (fun _ _ h => ⟨h.mse,Or.inr h⟩) ha

end ThreeSensors.Model
