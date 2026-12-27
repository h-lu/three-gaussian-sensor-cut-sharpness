module

public import Solution.ProjectionCost

/-! The average ambiguity of the value given its bin and the old label is
bounded by the mean absolute information deviation plus a constant. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD

variable {I : Type} [Fintype I] [Nonempty I]

theorem min_le_avg (f : I → ℝ) : ∃ i, f i ≤ avg f := by
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨i,(avg_const (I := I) (f i)).symm.trans_le
    (avg_mono (fun j => h j (Finset.mem_univ _)))⟩

theorem avg_log_le {f : I → ℝ} (hf : ∀ i, 0 < f i) {u : ℝ} (hu : 0 < u)
    (h : avg f ≤ u) : avg (fun i => log (f i)) ≤ log u := by
  have hh (i : I) : log (f i) - log u ≤ f i * u⁻¹ - 1 := by
    rw [← log_div (hf i).ne' hu.ne',← div_eq_mul_inv]
    exact log_le_sub_one_of_pos (div_pos (hf _) hu)
  have he := avg_mono hh
  rw [avg_sub,avg_sub,avg_const,avg_const,avg_mul',← div_eq_mul_inv] at he
  linarith [(div_le_one hu).mpr h]

theorem upper_mass {x y M c : ℝ} (hx : 0 < x) (hy : 0 < y) (hm : exp c ≤ M) :
    x + 2/M * y ≤ x * 3 * exp |log y - log x - c| := by
  have h₁ := exp_le_exp.mpr (le_abs_self (log y - log x - c))
  rw [exp_sub,exp_sub,exp_log hy,exp_log hx] at h₁
  have h₂ := one_le_exp_iff.mpr (abs_nonneg (log y - log x - c))
  have h₃ : y / x / M ≤ exp |log y - log x - c| :=
    (div_le_div_of_nonneg_left (div_pos hy hx).le (exp_pos _) hm).trans h₁
  have hm' := (exp_pos c).trans_le hm
  have he : 2/M*y = 2*x*(y/x/M) := by field_simp
  rw [he]
  linarith [mul_le_mul_of_nonneg_left h₃ hx.le,mul_le_mul_of_nonneg_left h₂ hx.le]

namespace Bins
variable {p M : ℕ} [Fact p.Prime] (z : I → ZMod p) (L : Setoid I)

omit [Nonempty I] in
theorem average_info (hm : 0 < M) (hp : M ≤ p)
    (he : exp (h (Setoid.ker z) L) ≤ (M:ℝ)) (i : I) :
    avg (fun a => info (Setoid.ker z) (label (p/M) z a ⊓ L) i) ≤
      log 3 + |info (Setoid.ker z) L i - h (Setoid.ker z) L| := by
  let P := Setoid.ker z
  let d := |info P L i - h P L|
  let m := size (P ⊓ L) i
  have hx := size_pos (P ⊓ L) i
  have ht := (mean_mass L z hm hp i).trans (upper_mass hx (size_pos L i) he)
  have hh := avg_log_le (f := fun a => size (label (p/M) z a ⊓ L) i)
    (fun _ => size_pos _ _) (show 0 < m * 3 * exp d by unfold m; positivity) ht
  have e (a : ZMod p) : info P (label (p/M) z a ⊓ L) i =
      log (size (label (p/M) z a ⊓ L) i) - log m := by
    have hl : P ≤ label (p/M) z a :=
      fun _ _ h => congrArg (fun x => bin (p/M) (a*x)) h
    rw [info,← inf_assoc,inf_eq_left.mpr hl]
  change avg (fun a => info P (label (p/M) z a ⊓ L) i) ≤ log 3 + d
  rw [avg_congr e,avg_sub,avg_const]
  have hm' : 0 < m := hx
  rw [log_mul (by positivity) (exp_pos _).ne',log_mul hm'.ne' (by positivity),log_exp] at hh
  linarith

theorem choose_bin (hm : 0 < M) (hp : M ≤ p)
    (he : exp (h (Setoid.ker z) L) ≤ (M:ℝ)) :
    ∃ a : ZMod p, h (Setoid.ker z) (label (p/M) z a ⊓ L) ≤
      log 3 + avg (fun i => |info (Setoid.ker z) L i - h (Setoid.ker z) L|) := by
  obtain ⟨a,ha⟩ := min_le_avg (fun a => h (Setoid.ker z) (label (p/M) z a ⊓ L))
  refine ⟨a,ha.trans ?_⟩
  simp only [h_eq]
  rw [avg_comm (fun a i => info (Setoid.ker z) (label (p/M) z a ⊓ L) i)]
  have ht := avg_mono (average_info z L hm hp he)
  rw [avg_add,avg_const] at ht
  simpa only [h_eq] using ht

end Bins
end ThreeSensors.FD
