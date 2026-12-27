module

public import Solution.OffsetSize

/-! Exact widths for the cover labels with a prescribed positive rate slack. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
namespace ThreeSensors.Offsets

variable {M : Model} {z : Block → ℝ} {s ε : ℝ} {a : Triple} {k : ℕ}

theorem places_le (hD : M.Demand a z s) (b : ℕ) (i : Sensor) :
    ((M.uDim i : ℝ) - a i) * b ≤
      (places (counts z s b) i : ℝ) + (Fintype.card Block + 1 : ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_right (hD i) (Nat.cast_nonneg (α := ℝ) b)
  rw [incident,add_mul,Finset.sum_mul] at h₁
  have h₂ (S : Block) : (if i ∈ S.val then z S else 0) * b ≤
      ((if i ∈ S.val then counts z s b (some S) else 0 : ℕ) : ℝ) + 1 := by
    split
    · exact (Nat.lt_floor_add_one _).le
    · simp
  have hh := Finset.sum_le_sum (s := Finset.univ) fun S _ => h₂ S
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at hh
  rw [places,Nat.cast_add,Nat.cast_sum]
  apply h₁.trans
  have h₀ : s * b < (counts z s b none : ℝ)+1 := Nat.lt_floor_add_one _
  linarith

def spare (m k : ℕ) : ℝ := 3 * (m : ℝ) + k * (Fintype.card Block + 1 : ℝ)

theorem spare_nonneg (m k : ℕ) : 0 ≤ spare m k := by unfold spare; positivity

def width (m k n : ℕ) (x : ℝ) := ⌈x * n + spare m k⌉₊

theorem width_le (m k n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (width m k n x : ℝ) ≤ x * n + (spare m k + 1) := by
  rw [← add_assoc]
  exact (Nat.ceil_lt_add_one (add_nonneg (mul_nonneg hx (Nat.cast_nonneg _))
    (spare_nonneg m k))).le

theorem choose_k (M : Model) (he : 0 < ε) :
    ∃ k : ℕ, ∀ i, 5 * (M.uDim i : ℝ) + 1 ≤ ε * (k + 5 : ℝ) := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun i => 5 * (M.uDim i : ℝ) + 1)
  obtain ⟨k,hk⟩ := exists_nat_gt (B/ε)
  exact ⟨k,fun i => (hB (Set.mem_range_self i)).trans
    ((div_le_iff₀' he).mp (by linarith))⟩

theorem bits_needed (ha : 0 ≤ a) (hD : M.Demand a z s)
    (hk : ∀ i, 5 * (M.uDim i : ℝ) + 1 ≤ ε * (k + 5 : ℝ)) (i : Sensor) (b : ℕ) :
    b + (scale k b + 3) * M.uDim i ≤
      width (M.uDim i) k (scale k b) (a i + ε) + k * places (counts z s b) i := by
  have hl := mul_le_mul_of_nonneg_left (places_le hD b i) (Nat.cast_nonneg (α := ℝ) k)
  have he := mul_le_mul_of_nonneg_right (hk i) (Nat.cast_nonneg (α := ℝ) b)
  unfold width
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  apply le_trans _ (add_le_add_left (Nat.le_ceil _) _)
  unfold scale spare
  push_cast
  linarith [mul_nonneg (show 0 ≤ a i from ha i) (Nat.cast_nonneg (α := ℝ) b)]

theorem width_ok (ha : 0 ≤ a) (hD : M.Demand a z s)
    (hk : ∀ i, 5 * (M.uDim i : ℝ) + 1 ≤ ε * (k + 5 : ℝ)) :
    ∀ᶠ b : ℕ in atTop, ∀ i, ((scale k b + 2) * M.uDim i + 1) *
      2^((scale k b+3)*M.uDim i) ≤
      2^(width (M.uDim i) k (scale k b) (a i+ε)) * 2^(k * places (counts z s b) i) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [affine_le_pow (((k:ℝ)+5)*M.uDim i) (2*M.uDim i+1)] with b hb
  have hu : (scale k b+2)*M.uDim i+1 ≤ 2^b := by
    apply Nat.cast_le (α := ℝ) |>.mp
    unfold scale
    push_cast
    linarith
  apply (Nat.mul_le_mul_right _ hu).trans
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (bits_needed ha hD hk i b)

end ThreeSensors.Offsets
