module

public import Solution.TwoSamples
public import Solution.Packing
public import Solution.Sequence

/-! A direct packing proof of the two-sensor sum bound at leading order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
open scoped Topology
namespace ThreeSensors.Model.TwoChart
variable {M : Model} {o : Order3} {free : Bool} {g l d n : ℕ}
  (C : M.TwoChart o free g l d) {K h b ε : ℝ} {c : M.Policy}

def loss (K h : ℝ) (c : M.Policy) (a : Index g l d n) (ω : M.Trial) :=
  ∑ s, (2*K/h)^2 * M.error c (M.move (C.draw h a s) ω)^2

theorem loss_nonneg (K h : ℝ) (c : M.Policy) (a : Index g l d n) (ω : M.Trial) :
    0 ≤ C.loss K h c a ω :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem good (hh : 0 < h) {a : Index g l d n} {ω : M.Trial} (ha : C.loss K h c a ω < 1)
    (s : Fin 3) : 2 * K * M.error c (M.move (C.draw h a s) ω) < h := by
  have ht := (Finset.single_le_sum (s := Finset.univ)
    (f := fun s => (2*K/h)^2 * M.error c (M.move (C.draw h a s) ω)^2)
    (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ s)).trans_lt ha
  rw [← mul_pow,div_mul_eq_mul_div] at ht
  apply (div_lt_one hh).mp
  nlinarith

theorem loss_bound (P : M.Centers ε) (hk : C.Bound K) (hh : 0 < h)
    (hr : 3 * K * (h*n) ≤ P.δ) (hm : M.MSE b c) (a : Index g l d n) :
    Integrable (C.loss K h c a) P.ρ ∧
    (∫ ω, C.loss K h c a ω ∂P.ρ) ≤ 12 * (K/h)^2 * (2:ℝ)^(-2*b) := by
  have h₁ s := P.mse_move ((C.draw_bound hk hh a s).trans hr) hm
  have hi s := (h₁ s).1.const_mul ((2*K/h)^2)
  refine ⟨integrable_finsetSum _ (fun s _ => hi s),?_⟩
  unfold loss
  rw [integral_finsetSum _ (fun s _ => hi s)]
  simp only [integral_const_mul]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun s _ =>
    mul_le_mul_of_nonneg_left (h₁ s).2 (sq_nonneg ((2*K/h))))).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem mesh_bound [IsProbabilityMeasure M.μ] (P : M.Centers ε) (hk : C.Bound K) (hn : 0 < n)
    (hh : 0 < h) (hr : 3 * K * (h*n) ≤ P.δ)
    (hε : 12 * (K/h)^2 * (2:ℝ)^(-2*b) ≤ ε)
    (hf : M.FiniteLengths c) (hm : M.MSE b c) :
    (1 - 2 * ε) * ((g : ℝ) + l + d) * log n ≤
    log 2 * (M.lengths c o.i + M.lengths c o.j + 3 * sideCharge (M.lengths c) o.k free) + 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  have hl a := C.loss_bound P hk hh hr hm a
  have he := P.sampled_bound (fun i : slots free => who o i) hf (I := Index g l d n)
    (y := fun a i => C.draw h a (which i)) (fun a i => (C.draw_bound hk hh a _).trans hr)
    (C.loss_nonneg K h c) (fun a => ⟨(hl a).1,(hl a).2.trans hε⟩)
    (fun _ a b ha hb => C.inject hk hh a b (C.good hh ha) (C.good hh hb))
  rw [charge o free (M.lengths c), Fintype.card_prod,Fintype.card_prod,card_mesh,card_mesh,
    card_mesh,← mul_assoc,← pow_add,← pow_add,Nat.cast_pow,Real.log_pow,
    Nat.cast_add,Nat.cast_add,← mul_assoc] at he
  exact he

include C in
theorem finite_bound (hv : M.Valid) (he : 0 < ε) (he' : ε < 1/2) :
    ∃ A : ℝ, ∀ᶠ b : ℝ in atTop, ∀ c : M.Policy, M.FiniteLengths c → M.MSE b c →
      (1-2*ε) * ((g : ℝ)+l+d) * b ≤
        M.lengths c o.i + M.lengths c o.j + 3 * sideCharge (M.lengths c) o.k free + A := by
  let := hv.prob
  obtain ⟨P⟩ := hv.centers he (by linarith)
  obtain ⟨K,hk⟩ := C.bound
  have hK := hk.pos
  have hP := P.pos
  let H := K * √(12/ε)
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨k,hk'⟩ := Mesh.size hH (show 0 < P.δ/(3 * K) by positivity)
  let D := (1 - 2*ε) * ((g : ℝ) + l + d)
  have hD : 0 ≤ D := mul_nonneg (by linarith) (by positivity)
  refine ⟨(1+D*k) / log 2,?_⟩
  filter_upwards [hk'] with b hb c hf hm
  obtain ⟨n,hn,hr,hlog⟩ := hb
  have heq : 12 * (K / (H / (2:ℝ)^b))^2 * (2:ℝ)^(-2*b) = ε := by
    rw [show -2*b = -(b*↑(2:ℕ)) by push_cast; ring,Real.rpow_neg (by norm_num),
      Real.rpow_mul_natCast (by norm_num),div_div_eq_mul_div,div_pow]
    unfold H
    rw [mul_pow K (√_),Real.sq_sqrt (by positivity)]
    field_simp
  have hl := C.mesh_bound P hk hn (by positivity) ((le_div_iff₀' (by positivity)).mp hr)
    heq.le hf hm
  have hm' := (mul_le_mul_of_nonneg_left hlog hD).trans hl
  change D * b ≤ _
  apply le_of_mul_le_mul_right _ log_two_pos
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne']
  linarith

end ThreeSensors.Model.TwoChart
