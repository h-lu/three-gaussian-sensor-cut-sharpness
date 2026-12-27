module

public import Solution.GroupCount

/-! The exact discrete union bound. With k bits per digit we allocate k+4
bits of sampling width per unit of weight. One bit absorbs the finite number
of classes when the inverse mesh grows. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
namespace ThreeSensors.Offsets
variable {M : Model} {z : Block → ℝ} {s : ℝ} {b k : ℕ}

def counts (z : Block → ℝ) (s : ℝ) (b : ℕ) : Counts
  | none => ⌊s*b⌋₊
  | some S => ⌊z S*b⌋₊

def sampleSize (k b : ℕ) : ℕ := 2^((k+4)*b)

theorem weight_le (hz : M.Admissible z s) (b : ℕ) (J : Finset Block) (E : Plane) :
    weight (counts z s b) J E ≤ M.quotientRank J E * b := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [weight,Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right (hz.rank J E) (Nat.cast_nonneg b))
  rw [add_mul,mul_assoc,Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hz.star
    (Nat.cast_nonneg b))) (Nat.cast_nonneg _)) (Finset.sum_le_sum fun S _ =>
      Nat.floor_le (mul_nonneg (hz.ordinary S) (Nat.cast_nonneg b)))

theorem slack {a r b k : ℕ} (h : a ≤ r*b) (hr : 1 ≤ r) :
    (2^(k+3))^a * 2^b ≤ (sampleSize k b)^r := by
  rw [sampleSize,← pow_mul,← pow_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ (k+3) * (r*b) + r*b := Nat.add_le_add (Nat.mul_le_mul_left _ h)
      ((one_mul b).symm.trans_le (Nat.mul_le_mul_right _ hr))
    _ = _ := by ring

theorem fiber_bound [DecidableEq Plane] (hz : M.Admissible z s) (k b : ℕ)
    (J : Finset Block) (E : Plane) :
    ∑ w ∈ (tests (counts z s b) k).filter (fun w => groupOf w = (J,E)),
      1 / (sampleSize k b : ℝ) ^ M.quotientRank (active w) (spanPairs w) ≤ 1 / (2:ℝ)^b := by
  let F := (tests (counts z s b) k).filter fun w => groupOf w = (J,E)
  rcases F.eq_empty_or_nonempty with he|⟨w,hw⟩
  · unfold F at he
    rw [he,Finset.sum_empty]
    positivity
  obtain ⟨hw',he⟩ := Finset.mem_filter.mp hw
  have hpos : 1 ≤ M.quotientRank J E := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    have hp := (weight_pos hw').trans_le (weight_le hz b _ _)
    exact Nat.pos_of_ne_zero fun hh => by rw [hh,zero_mul] at hp; omega
  have hle : F.card * 2^b ≤ (sampleSize k b)^M.quotientRank J E :=
    (Nat.mul_le_mul_right _ (group_count _ _ _ _)).trans (slack (weight_le hz b J E) hpos)
  have hN : 0 < sampleSize k b := by unfold sampleSize; positivity
  calc
    _ = ∑ _ ∈ F, 1 / (sampleSize k b : ℝ) ^ M.quotientRank J E := by
      apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨ha,hb⟩ := Prod.mk.inj (Finset.mem_filter.mp hw).2
      rw [ha,hb]
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,
        div_le_div_iff₀ (by positivity) (by positivity),one_mul]
      exact_mod_cast hle

theorem small_union (hz : M.Admissible z s) (k : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∑ w ∈ tests (counts z s b) k,
      1 / (sampleSize k b : ℝ) ^ M.quotientRank (active w) (spanPairs w) < 1 := by
  classical
  filter_upwards [eventually_ge_atTop (groups k).card] with b hb
  rw [← Finset.sum_fiberwise_of_maps_to (g := groupOf) (t := groups k)
    (fun w hw => mem_groups hw)]
  apply lt_of_le_of_lt (Finset.sum_le_sum (fun p _ => fiber_bound hz k b p.1 p.2))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_one (by positivity)]
  exact_mod_cast (hb.trans_lt (Nat.lt_two_pow_self (n := b)))

end ThreeSensors.Offsets
