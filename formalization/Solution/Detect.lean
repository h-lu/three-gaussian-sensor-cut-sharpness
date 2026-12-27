module

public import Solution.Grid

/-! If an output is a multiple of a sufficiently large modulus in a
fixed rational lattice, a bounded discrepancy is necessarily zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FieldCode

theorem Whole.gap {x : ℚ} (h : Whole x) (hne : x ≠ 0) : (1 : ℝ) ≤ |(x : ℝ)| := by
  obtain ⟨z,rfl⟩ := h
  have hz : z ≠ 0 := by exact_mod_cast hne
  have hu : (1 : ℤ) ≤ |z| := Int.add_one_le_of_lt (abs_pos.mpr hz)
  exact_mod_cast hu

theorem Grid.detect {E I : Type} [AddCommGroup E] [Module ℚ E] [Fintype I]
    {P : E → Prop} (h : Grid P) (f : I → E →ₗ[ℚ] ℚ) (B : I → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : ℝ} {m : ℕ}, 0 < Q → C*Q < m →
      ∀ (i : I) (x : E), P x → |((m * f i x : ℚ) : ℝ)| ≤ Q * B i → m * f i x = 0 := by
  obtain ⟨d,hd,hh⟩ := h.rows f
  obtain ⟨U,hU⟩ := Finite.bddAbove_range (fun i => d * B i)
  let C := max 1 U
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C,hc,fun {Q m} hQ hm i x hx hb => ?_⟩
  by_contra hn
  have hne : f i x ≠ 0 := right_ne_zero_of_mul hn
  have h1 := (hh i x hx).gap (mul_ne_zero (by positivity) hne)
  have hu : d * B i ≤ C := (hU (Set.mem_range_self i)).trans (le_max_right _ _)
  push_cast at hb h1
  rw [abs_mul,Nat.abs_cast] at hb h1
  apply (not_le.mpr hm)
  calc
    _ ≤ (m : ℝ) * (d * |(f i x : ℝ)|) := le_mul_of_one_le_right (Nat.cast_nonneg _) h1
    _ = d * (m * |(f i x : ℝ)|) := by ring
    _ ≤ d * (Q * B i) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = d * B i * Q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hu hQ.le

end ThreeSensors.FieldCode
