module

public import Solution.GridSeparation

/-! Encoding each letter position with the same coefficient for every
input of a tested linear form. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter Real
open scoped Topology
namespace ThreeSensors.Degrees.Alphabet
variable {S : Finset ℝ} {D l : ℕ} (W : Alphabet S D)

open Classical in
def inputs (t : Fin l → ℝ) (a : ℝ) := Finset.univ.image (fun x => a * W.mix t x)

open Classical in
def outputs (t : Fin l → ℝ) (a : ℝ) :=
  (W.tuples l).image (fun z => a * (∑ i, t i * z i))

theorem card_outputs (t : Fin l → ℝ) (a : ℝ) :
    (W.outputs t a).card ≤ 2^(W.q*l) := Finset.card_image_le.trans (W.card_tuples _)

theorem covers_block (t : Fin l → ℝ) (a : ℝ) :
    Covers S D (W.inputs t a) (W.outputs t a) := by
  classical
  intro n hn c hc x hx
  choose w _ hw using fun i => Finset.mem_image.mp (show x i ∈ W.inputs t a from hx i)
  let z (j : Fin l) := ∑ i, c i * (w i j).val
  have hz : z ∈ W.tuples l := Fintype.mem_piFinset.mpr fun j =>
    W.covers n hn c hc (fun i => (w i j).val) (fun i => (w i j).property)
  refine Finset.mem_image.mpr ⟨z,hz,?_⟩
  simp only [z,Finset.mul_sum,← hw,mix]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem input_sep {t : Fin l → ℝ} {a : ℝ} (ha : 0 < a)
    (ht : ∀ x y : W.Word l, x ≠ y → 1 < |W.mix t x - W.mix t y|)
    {x y : W.Word l} (hne : x ≠ y) :
    a < |a * W.mix t x - a * W.mix t y| := by
  rw [← mul_sub,abs_mul,abs_of_pos ha]
  exact lt_mul_of_one_lt_right ha (ht _ _ hne)

theorem card_inputs {t : Fin l → ℝ} {a : ℝ} (ha : 0 < a)
    (ht : ∀ x y : W.Word l, x ≠ y → 1 < |W.mix t x - W.mix t y|) :
    (W.inputs t a).card = 2^(W.p*l) := by
  have hi : Function.Injective (fun x => a * W.mix t x) := by
    intro x y e
    dsimp only at e
    by_contra hne
    have h := W.input_sep ha ht hne
    rw [e,sub_self,abs_zero] at h
    exact ha.not_gt h
  rw [inputs,Finset.card_image_of_injective _ hi,Finset.card_univ,W.card_word]

theorem separated {t : Fin l → ℝ} {a : ℝ} (ha : 0 < a)
    (ht : ∀ x y : W.Word l, x ≠ y → 1 < |W.mix t x - W.mix t y|) :
    ∀ x ∈ W.inputs t a, ∀ y ∈ W.inputs t a, x ≠ y → a < |x-y| := by
  intro x hx y hy he
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hy
  exact W.input_sep ha ht (fun e => he (by rw [e]))

theorem lengths {r H C K R : ℝ} (hr : W.q+1 < r*W.p) (hh : 0 < H)
    (hc : 0 < C) (hk : 0 < K) (hR : 0 < R) :
    ∀ᶠ b : ℝ in atTop, ∃ n : ℕ, b ≤ r * (W.p*n : ℝ) ∧ (W.q*n : ℝ) ≤ b ∧
      H/(2:ℝ)^b * (n * (C * W.size n * K)) ≤ R := by
  let L := (W.q:ℝ) + 1
  have hL : 0 < L := by unfold L; positivity
  have ht : Tendsto (fun b : ℝ => ⌊b/L⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hL)
  have hp : Tendsto (fun n : ℕ => (2*H*C*K) * (n / 2^n : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1
      (by norm_num : (1:ℝ) < 2)).const_mul (2*H*C*K)
  have hb : Tendsto (fun n : ℕ => (r*W.p-L) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hr)
  filter_upwards [eventually_ge_atTop 0,ht.eventually (hp.eventually_le_const hR),
    ht.eventually (hb.eventually (eventually_ge_atTop L))] with b hb' hu hv
  let n := ⌊b/L⌋₊
  have he : (n:ℝ)*L ≤ b := (le_div_iff₀ hL).mp (Nat.floor_le (div_nonneg hb' hL.le))
  have he' : b < ((n:ℝ)+1)*L := (div_lt_iff₀ hL).mp (Nat.lt_floor_add_one _)
  change L ≤ (r*W.p-L) * (n:ℝ) at hv
  refine ⟨n,by linarith,?_,?_⟩
  · unfold L at he
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hpow : (2:ℝ)^(W.q*n) * 2^n ≤ 2^b := by
    rw [← pow_add,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    unfold L at he
    linarith
  refine le_trans ?_ hu
  change H/(2:ℝ)^b * (n * (C * W.size n * K)) ≤ (2*H*C*K) * (n / 2^n : ℝ)
  rw [size,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α := ℝ) n)]

end ThreeSensors.Degrees.Alphabet
