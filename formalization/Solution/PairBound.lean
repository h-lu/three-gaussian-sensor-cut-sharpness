module

public import Solution.RationalPair
public import Solution.IntegralCharge
public import Solution.Sequence

/-! Integration over the common centers and private randomness. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real MeasureTheory Filter
open scoped Topology
namespace ThreeSensors.Model

theorem Centers.mass_le_one {M : Model} [IsProbabilityMeasure M.μ] {ε : ℝ} (P : M.Centers ε) :
    P.ρ.real Set.univ ≤ 1 := by
  simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top M.law Set.univ)
    (P.le_law Set.univ)

namespace RationalPair
open PairMesh FD
variable {M : Model} {o : Order3} {r : ℚ} {d l n : ℕ}
  (C : M.RationalPair o r d l) {K h ε b : ℝ} {c : M.Policy}

def effective (r : ℚ) (d l : ℕ) (ε : ℝ) : ℝ :=
  (1-ε) * demand r d l - factor r * ε * (2 * (d+l : ℝ))

theorem chargeAt_le (P : M.Centers ε) (hf : M.FiniteLengths c) {I : Type} [Fintype I]
    [Nonempty I] (i : Sensor) (y : I → M.X) (hy : ∀ a, ‖y a‖ ≤ P.δ) :
    IntegralBound P.ρ (chargeAt c i y) (M.lengths c i) :=
  IntegralBound.avg (f := fun a ω => M.bits c i (M.move (y a) ω)) fun a =>
    ⟨(P.lengths_move (hy a) hf i).1,(P.lengths_move (hy a) hf i).2⟩

theorem mesh_bound [IsProbabilityMeasure M.μ] (P : M.Centers ε) (hk : C.Bound K) (hn : 0 < n)
    (hh : 0 < h) (hr : 2 * K * (h*n) ≤ P.δ)
    (hε : (2*K/h)^2 * (2:ℝ)^(-2*b) ≤ ε)
    (hf : M.FiniteLengths c) (hm : M.MSE b c) :
    effective r d l ε * log n ≤
    log 2 * weights r (M.lengths c o.i) (M.lengths c o.j) (M.lengths c o.k) + factor r * log 2 := by
  let : NeZero n := ⟨hn.ne'⟩
  have hu (a : Index d l n) := (hk.u _).trans
    (mul_le_mul_of_nonneg_left (norm_point hh a) hk.pos.le)
  have hv (a : Index d l n) := (hk.v _).trans
    (mul_le_mul_of_nonneg_left (norm_point hh a) hk.pos.le)
  have hx (a : Sample d l n) : ‖C.shift h a‖ ≤ P.δ :=
    (norm_add_le_of_le (hu a.1) (hv a.2)).trans (by linarith)
  have hr' : K * (h*n) ≤ P.δ := by
    linarith [mul_nonneg hk.pos.le (mul_nonneg hh.le (Nat.cast_nonneg (α := ℝ) n))]
  have hi := chargeAt_le P hf o.i (fun a : Index d l n => C.u (point h a))
    (fun a => (hu a).trans hr')
  have hj := chargeAt_le P hf o.j (fun a : Index d l n => C.v (point h a))
    (fun a => (hv a).trans hr')
  have hk' := chargeAt_le P hf o.k (C.shift (n := n) h) hx
  have hp : IntegralBound P.ρ (fun ω => avg (fun a : Sample d l n => C.loss K h c a ω)) ε := by
    apply IntegralBound.avg (f := C.loss K h c)
    intro a
    have he := P.mse_move (hx a) hm
    exact ⟨he.1.const_mul _,by
      unfold loss
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left he.2 (sq_nonneg _)).trans hε⟩
  have hq := Draw.charge_nonneg r
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hd : 0 ≤ demand r d l := by unfold demand; positivity
  have h₁ := (((hi.add hj).left (show 0 ≤ 1+Draw.charge r by positivity)).add
    (hk'.left (show 0 ≤ 1+2*Draw.charge r by positivity))).left log_two_pos.le
  have h₂ := ((IntegralBound.const P.mass_le_one log_two_pos.le).add
    (hp.right (show 0 ≤ 2 * (d+l : ℝ) * log n by positivity))).left
      (show 0 ≤ factor r by unfold factor; positivity)
  have ht := (h₁.add h₂).lower (C.pointwise hk hh hn c)
  have ht' := (mul_le_mul_of_nonneg_right P.mass (mul_nonneg hd hl)).trans ht
  unfold effective weights
  linarith only [ht']

theorem effective_nonneg (r : ℚ) (d l : ℕ) (he : ε < 1/6) : 0 ≤ effective r d l ε := by
  have hq := Draw.charge_nonneg r
  have h₁ : 0 ≤ 1 - ε := by linarith
  have h₂ : 0 ≤ (1-ε) * (1+2*Draw.charge r) - factor r * ε * 2 := by
    unfold factor
    nlinarith [mul_le_mul_of_nonneg_right he.le hq]
  unfold effective demand
  linarith only [mul_nonneg h₂ (show 0 ≤ (d+l : ℝ) by positivity),
    mul_nonneg h₁ (Nat.cast_nonneg (α := ℝ) d)]

include C in
theorem finite_bound (hv : M.Valid) (he : 0 < ε) (he' : ε < 1/6) :
    ∃ A : ℝ, ∀ᶠ b : ℝ in atTop, ∀ c : M.Policy, M.FiniteLengths c → M.MSE b c →
      effective r d l ε * b ≤
        weights r (M.lengths c o.i) (M.lengths c o.j) (M.lengths c o.k) + A := by
  let := hv.prob
  obtain ⟨P⟩ := hv.centers he (by linarith)
  obtain ⟨K,hk⟩ := C.bound
  have hK := hk.pos
  have hP := P.pos
  let H := 2 * K * √(1/ε)
  have hH : 0 < H := by unfold H; positivity
  obtain ⟨k,hk'⟩ := Mesh.size hH (show 0 < P.δ/(2 * K) by positivity)
  refine ⟨(factor r * log 2 + effective r d l ε * k) / log 2,?_⟩
  filter_upwards [hk'] with b hb c hf hm
  obtain ⟨n,hn,hr,hlog⟩ := hb
  have heq : (2*K / (H / (2:ℝ)^b))^2 * (2:ℝ)^(-2*b) = ε := by
    rw [show -2*b = -(b*↑(2:ℕ)) by push_cast; ring,Real.rpow_neg (by norm_num),
      Real.rpow_mul_natCast (by norm_num),div_div_eq_mul_div,div_pow]
    unfold H
    rw [mul_pow (2*K) (√_),Real.sq_sqrt (by positivity)]
    field_simp
  have hl := C.mesh_bound P hk hn (by positivity) ((le_div_iff₀' (by positivity)).mp hr)
    heq.le hf hm
  have hm' := (mul_le_mul_of_nonneg_left hlog (effective_nonneg r d l he')).trans hl
  apply le_of_mul_le_mul_right _ log_two_pos
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne']
  linarith

end RationalPair
end ThreeSensors.Model
