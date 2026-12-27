module

public import Solution.LayerScale
public import Solution.SampleDigits

/-! Guard bits and the count of physical bits at any real precision. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

theorem precision_choice {l d : ℕ} (hl : 0 < l) (hd : 0 < d) (U : ℝ) :
    ∃ u : ℝ, ∀ b : ℝ, 0 ≤ b → ∃ n : ℕ, ∃ A : ℝ, 0 < A ∧
      A^l = (2 : ℝ)^b ∧ U * A ≤ ((2 : ℝ)^n)^d ∧
      (n : ℝ) ≤ b/(l*(d : ℝ)) + u := by
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt U (by norm_num : (1 : ℝ) < 2)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl' : (0 : ℝ) < l := by positivity
  refine ⟨1+g,fun b hb => ?_⟩
  let m := ⌈b/(l*(d : ℝ))⌉₊
  let A := (2 : ℝ)^(b/l)
  refine ⟨m+g,A,by unfold A; positivity,?_,?_,?_⟩
  · unfold A
    rw [← Real.rpow_mul_natCast (by norm_num),div_mul_cancel₀ b hl'.ne']
  · apply (mul_le_mul_of_nonneg_right hg.le (show 0 ≤ A by unfold A; positivity)).trans
    unfold A
    rw [← pow_mul,← Real.rpow_natCast,← Real.rpow_add (by norm_num),← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have hm : b/l ≤ (m : ℝ)*d := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < d)).mp
      rw [div_div]
      exact Nat.le_ceil _
    nlinarith
  · rw [Nat.cast_add,← add_assoc]
    exact add_le_add_left (Nat.ceil_lt_add_one (by positivity)).le _

theorem gain_bound {Q H C D A : ℝ} {d : ℕ} (hQ : 0 < Q) (hH : 0 < H) (hA : 0 < A)
    (hc : H * C * A ≤ Q^d) (hd : |D| * Q^d ≤ C * Q) : H * |D| * A ≤ Q := by
  have he := mul_le_mul_of_nonneg_left hd (mul_nonneg hH.le hA.le)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < Q^d)
  linarith only [he,mul_le_mul_of_nonneg_left hc hQ.le]

theorem larger_power {C : ℝ} {g : ℕ} (hc : C < (2 : ℝ)^g) (n : ℕ) :
    C * (((2 : ℕ)^n : ℕ) : ℝ) < (((2 : ℕ)^(g+n) : ℕ) : ℝ) := by
  push_cast
  rw [pow_add]
  exact mul_lt_mul_of_pos_right hc (by positivity)

theorem length_bound {s p g d m l n : ℕ} {u a b : ℝ} (hl : 0 < l) (hd : 0 < d)
    (hs : (s : ℝ) ≤ l * (d : ℝ) * a) (hb : 0 ≤ b)
    (hn : (n : ℝ) ≤ b/(l*(d : ℝ)) + u) :
    ((1 + (p*d*m*l + (g+n)*s) : ℕ) : ℝ) ≤
      a*b + (1 + (p : ℝ)*d*m*l + (g+u)*s) := by
  have hx : b/(l*(d : ℝ))*s ≤ a*b := by
    apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ b/(l*(d : ℝ)))).trans_eq
    field_simp
  push_cast
  linarith only [hx,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg s)]

end ThreeSensors.FieldCode
