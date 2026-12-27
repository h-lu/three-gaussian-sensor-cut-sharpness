module

public import Solution.RationalChange

/-! Conditional information concentrates for a stable draw. The finite
bound follows by testing against the shorter of two descriptions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD
variable {I : Type} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem abs_avg_le (f : I → ℝ) : |avg f| ≤ avg (fun i => |f i|) := by
  unfold avg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I))]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem info_distance (P : Setoid I) {L Q : Setoid I} (hl : L ≤ Q) :
    avg (fun i => |info P L i - info P Q i|) ≤ h P Q - h P L + 2 * log 2 := by
  let f (i : I) := min (info P L i) (info P Q i)
  have ht : h P L ≤ avg (fun i => f i + log 2) := by
    apply h_test
    intro i T hs hd
    have h₁ := sum_info P L i hs hd
    have h₂ := sum_info P Q i (hs.trans (cell_le hl i)) hd
    calc
      _ ≤ ∑ j ∈ T, (exp (-info P L j) + exp (-info P Q j)) / 2 := by
        apply Finset.sum_le_sum
        intro j hj
        rw [neg_add,exp_add,exp_neg (log 2),exp_log (by norm_num),← div_eq_mul_inv]
        apply div_le_div_of_nonneg_right _ (by norm_num)
        unfold f
        rcases min_choice (info P L j) (info P Q j) with e|e
        · rw [e]
          exact le_add_of_nonneg_right (exp_pos _).le
        · rw [e]
          exact le_add_of_nonneg_left (exp_pos _).le
      _ ≤ 1 := by rw [← Finset.sum_div,Finset.sum_add_distrib]; linarith
  rw [avg_add,avg_const] at ht
  have he (i : I) : |info P L i - info P Q i| = info P L i + info P Q i - 2 * f i := by
    unfold f
    rcases le_total (info P L i) (info P Q i) with h|h
    · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  rw [avg_congr he,avg_sub,avg_add,avg_mul,← h_eq,← h_eq]
  linarith

namespace Draw
variable {E : Type} [AddCommGroup E]

omit [Nonempty I] in
theorem fixed_info (f : I → E) (L : Setoid I) (a : I × I) :
    info (Setoid.ker (fun w : I × I => f w.1 + f w.2)) (L.prod ⊥) a =
      info (Setoid.ker f) L a.1 := by
  have e : Setoid.ker (fun w : I × I => f w.1 + f w.2) ⊓ L.prod ⊥ =
      (Setoid.ker f ⊓ L).prod ⊥ := by
    apply Setoid.ext
    intro w v
    change ((f w.1 + f w.2 = f v.1 + f v.2) ∧ L w.1 v.1 ∧ w.2 = v.2) ↔
      (f w.1 = f v.1 ∧ L w.1 v.1) ∧ w.2 = v.2
    rw [and_assoc]
    exact and_congr_left fun h => by rw [h.2,add_left_inj]
  rw [info,e,size_prod,size_prod,size_bot,mul_one,mul_one]
  rfl

omit [Nonempty I] in
theorem fixed_info' (f : I → E) (L : Setoid I) (a : I × I) :
    info (Setoid.ker (fun w : I × I => f w.1 + f w.2)) ((⊥ : Setoid I).prod L) a =
      info (Setoid.ker f) L a.2 := by
  have e : Setoid.ker (fun w : I × I => f w.1 + f w.2) ⊓ (⊥ : Setoid I).prod L =
      (⊥ : Setoid I).prod (Setoid.ker f ⊓ L) := by
    apply Setoid.ext
    intro w v
    change ((f w.1 + f w.2 = f v.1 + f v.2) ∧ w.1 = v.1 ∧ L w.2 v.2) ↔
      w.1 = v.1 ∧ f w.2 = f v.2 ∧ L w.2 v.2
    conv_rhs => rw [and_left_comm]
    exact and_congr_left fun h => by rw [h.1,add_right_inj]
  rw [info,e,size_prod,size_prod,size_bot,one_mul,one_mul]
  rfl

theorem concentration (f : I → E) (L : Setoid I) :
    avg (fun i => |info (Setoid.ker f) L i - h (Setoid.ker f) L|) ≤
      2 * (h (Setoid.ker (fun w : I × I => f w.1 + f w.2)) (L.prod L) - h (Setoid.ker f) L)
        + 4 * log 2 := by
  let P := Setoid.ker (fun w : I × I => f w.1 + f w.2)
  let t := info (Setoid.ker f) L
  let u := info P (L.prod L)
  have h₁ : L.prod (⊥ : Setoid I) ≤ L.prod L :=
    fun _ _ e => ⟨e.1,(show (⊥ : Setoid I) ≤ L from bot_le) e.2⟩
  have h₂ : (⊥ : Setoid I).prod L ≤ L.prod L :=
    fun _ _ e => ⟨(show (⊥ : Setoid I) ≤ L from bot_le) e.1,e.2⟩
  have hu := info_distance P h₁
  have hv := info_distance P h₂
  unfold P at hu hv
  simp only [fixed_info,fixed_info',h_fix_right,h_fix_left] at hu hv
  calc
    _ ≤ avg (fun w : I × I => |t w.1 - t w.2|) := by
      rw [avg_prod]
      apply avg_mono
      intro i
      have he := abs_avg_le (fun j => t i - t j)
      rw [avg_sub,avg_const] at he
      rw [h_eq]
      exact he
    _ ≤ avg (fun w : I × I => |t w.1 - u w| + |t w.2 - u w|) := by
      apply avg_mono
      intro w
      rw [abs_sub_comm (t w.2) (u w)]
      exact abs_sub_le _ _ _
    _ ≤ _ := by
      rw [avg_add]
      unfold t u P
      linarith only [hu,hv]

end Draw
end ThreeSensors.FD
