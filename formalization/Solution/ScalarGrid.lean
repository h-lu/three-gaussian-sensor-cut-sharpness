module

public import Solution.GridBlock
public import Solution.Kraft

/-! For any finite family of coefficients and arities, the exact scalar
output set has at most one bit per unit precision. The input cardinality
can approach this exponent from below. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
namespace ThreeSensors

structure ScalarGrid where
  A : Finset ℝ
  B : Finset ℝ
  nonempty : A.Nonempty

namespace ScalarGrid

instance (G : ScalarGrid) : Nonempty G.A := G.nonempty.to_subtype

structure Good (G : ScalarGrid) (S : Finset ℝ) (D : ℕ) (r H R b : ℝ) : Prop where
  small : ∀ x ∈ G.A, |x| ≤ R
  sep : ∀ x ∈ G.A, ∀ y ∈ G.A, x ≠ y → H / (2:ℝ)^b < |x-y|
  large : b * log 2 ≤ r * log G.A.card
  out : (G.B.card:ℝ) ≤ (2:ℝ)^b
  covers : Degrees.Covers S D G.A G.B

theorem exists_good (S : Finset ℝ) (D : ℕ) {r H R : ℝ} (hr : 1 < r) (hh : 0 < H) (hR : 0 < R) :
    ∀ᶠ b : ℝ in atTop, ∃ G : ScalarGrid, G.Good S D r H R b := by
  obtain ⟨W,hw⟩ := Degrees.alphabet S D (show 1 < (r+1)/2 by linarith)
  obtain ⟨C,hC,hs⟩ := W.separate
  obtain ⟨K,hK,hk⟩ := W.bounded
  have hp : 0 < (W.p:ℝ) := by exact_mod_cast W.pos
  have hq : (W.q:ℝ)+1 < r*W.p := hw.trans_lt (by nlinarith)
  filter_upwards [W.lengths hq hh hC hK hR] with b hb
  obtain ⟨l,hl,ho,hu⟩ := hb
  obtain ⟨t,ht,he⟩ := hs l
  let a := H/(2:ℝ)^b
  have ha : 0 < a := by unfold a; positivity
  have hc := W.card_inputs ha he
  have hn : (W.inputs t a).Nonempty := Finset.card_pos.mp (by rw [hc]; positivity)
  refine ⟨⟨_,W.outputs t a,hn⟩,?_,W.separated ha he,?_,?_,W.covers_block t a⟩
  · intro x hx
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (show x ∈ W.inputs t a from hx)
    rw [abs_mul,abs_of_pos ha]
    exact (mul_le_mul_of_nonneg_left (W.mix_bound ht hk u) ha.le).trans hu
  · change b * log 2 ≤ r * log (W.inputs t a).card
    rw [hc,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl log_two_pos.le
  · apply (Nat.cast_le (α := ℝ) |>.mpr (W.card_outputs t a)).trans
    rw [Nat.cast_pow,Nat.cast_ofNat,← rpow_natCast,Nat.cast_mul]
    exact rpow_le_rpow_of_exponent_le (by norm_num) ho

end ScalarGrid
end ThreeSensors
