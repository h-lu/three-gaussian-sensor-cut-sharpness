module

public import Solution.GridDigits
public import Solution.FiniteSelection
import Mathlib.Tactic.FinCases

/-! A bounded alphabet and a single finite set containing all tested
outputs and all digit differences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Degrees

structure Alphabet (S : Finset ℝ) (D : ℕ) where
  A : Finset ℝ
  B : Finset ℝ
  p : ℕ
  q : ℕ
  pos : 0 < p
  card : A.card = 2^p
  out : B.card ≤ 2^q
  covers : Covers S D A B
  diff : ∀ x ∈ A, ∀ y ∈ A, x-y ∈ B

theorem alphabet (S : Finset ℝ) (D : ℕ) {r : ℝ} (hr : 1 < r) :
    ∃ W : Alphabet S D, W.q + 1 ≤ r * W.p := by
  classical
  let T := insert 1 (insert (-1) S)
  let n := D + 2
  obtain ⟨d,e,hd,he,⟨F⟩⟩ := exists_frame T (show 1 < (1+r)/2 by linarith)
  obtain ⟨c,hc⟩ := F.card_outputs n
  have hh : 0 < r*d-e := by
    have hd' : 0 < (d:ℝ) := by positivity
    nlinarith [mul_lt_mul_of_pos_right hr hd']
  obtain ⟨k,hk⟩ := exists_nat_gt (((c:ℝ)*e+1)/(r*d-e))
  have hk' := (div_lt_iff₀ hh).mp hk
  have hk0 : 0 < k := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    exact lt_trans (by positivity) hk
  have cov : Covers S D (F.alphabet k) (F.outputs n k) :=
    fun t ht f hf => F.covers n k t (ht.trans (Nat.le_add_right _ _)) f
      (fun i => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hf i)))
  have sub (x) (hx : x ∈ F.alphabet k) (y) (hy : y ∈ F.alphabet k) :
      x-y ∈ F.outputs n k := by
    have h₁ : ∀ i : Fin 2, ![(1:ℝ),-1] i ∈ T := by
      intro i
      fin_cases i <;> simp [T]
    have h₂ : ∀ i : Fin 2, ![x,y] i ∈ F.alphabet k := by
      intro i
      fin_cases i
      · exact hx
      · exact hy
    simpa [Fin.sum_univ_two,sub_eq_add_neg] using F.covers n k 2 (Nat.le_add_left _ _) _ h₁ _ h₂
  refine ⟨⟨_,_,k*d,(k+c)*e,Nat.mul_pos hk0 hd,F.card_alphabet k,hc k,cov,sub⟩,?_⟩
  dsimp only
  push_cast
  linarith

namespace Alphabet
variable {S : Finset ℝ} {D : ℕ} (W : Alphabet S D)

abbrev Word (l : ℕ) := Fin l → W.A

theorem card_word (l : ℕ) : Fintype.card (W.Word l) = 2^(W.p*l) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,W.card,pow_mul]

theorem bounded : ∃ C : ℝ, 0 < C ∧ ∀ a : W.A, |a.val| ≤ C := by
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun a : W.A => |a.val|)
  exact ⟨|C|+1,by positivity,fun a =>
    (hC (Set.mem_range_self _)).trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))⟩

end Alphabet
end ThreeSensors.Degrees
