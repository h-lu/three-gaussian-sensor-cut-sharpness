module

public import Solution.GridAlphabet

/-! Embed long words in one real coordinate with a lower bound on every
nonzero difference. Extra room in the exponent pays for the union bound. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Degrees.Alphabet
open Separation
variable {S : Finset ℝ} {D l : ℕ} (W : Alphabet S D)

def size (l : ℕ) : ℕ := 2^(W.q*l+1)

def mix (t : Fin l → ℝ) (x : W.Word l) := ∑ i, t i * (x i).val

def tuples (l : ℕ) := Fintype.piFinset fun _ : Fin l => W.B

theorem card_tuples (l : ℕ) : (W.tuples l).card ≤ 2^(W.q*l) := by
  rw [tuples,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left W.out _

theorem rank_pos {v : Fin l → ℝ} (hv : v ≠ 0) : 1 ≤ rank v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  have : Nontrivial (Submodule.span ℝ (Set.range v)) :=
    ⟨⟨⟨v i,Submodule.subset_span (Set.mem_range_self _)⟩,0,fun he => hi (congrArg Subtype.val he)⟩⟩
  exact finrank_pos

theorem separate : ∃ C : ℝ, 0 < C ∧ ∀ l : ℕ, ∃ t : Fin l → ℝ,
    (∀ i, |t i| ≤ C * W.size l) ∧ ∀ x y : W.Word l, x ≠ y →
      1 < |W.mix t x - W.mix t y| := by
  classical
  obtain ⟨C,hC,h⟩ := finite_selection W.B.finite_toSet (show (0 : ℝ) ≤ 1 from zero_le_one)
  refine ⟨C,hC,fun l => ?_⟩
  let s := (W.tuples l).erase 0
  have hN : 0 < W.size l := by unfold size; positivity
  have hN' : (1:ℝ) ≤ W.size l := by exact_mod_cast hN
  have ht : ∑ w ∈ s, 1 / (W.size l : ℝ)^(rank w) < 1 := by
    calc
      _ ≤ ∑ _w ∈ s, 1 / (W.size l : ℝ) := Finset.sum_le_sum fun w hw =>
        one_div_le_one_div_of_le (by positivity)
          (le_self_pow₀ hN' (Nat.ne_of_gt (rank_pos (Finset.mem_erase.mp hw).1)))
      _ < 1 := by
        have he : s.card < W.size l := by
          apply lt_of_le_of_lt (Finset.card_erase_le.trans (W.card_tuples l))
          unfold size
          rw [pow_succ]
          have : 0 < 2^(W.q*l) := by positivity
          omega
        rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_lt_one (by positivity)]
        exact_mod_cast he
  obtain ⟨t,h₁,h₂⟩ := h hN (s := s) (v := id)
    (fun _ hw => Fintype.mem_piFinset.mp (Finset.mem_erase.mp hw).2) ht
  refine ⟨t,h₁,fun x y hne => ?_⟩
  let w : Fin l → ℝ := fun i => (x i).val - (y i).val
  have hw : w ∈ s := by
    rw [show s = _ from rfl,Finset.mem_erase]
    exact ⟨fun e => hne (funext fun i => Subtype.ext (sub_eq_zero.mp (congrFun e i))),
      Fintype.mem_piFinset.mpr fun i => W.diff _ (x i).property _ (y i).property⟩
  simpa [mix,w,mul_sub,Finset.sum_sub_distrib,Real.norm_eq_abs] using h₂ w hw

theorem mix_bound {t : Fin l → ℝ} {C K : ℝ} (hc : ∀ i, |t i| ≤ C * W.size l)
    (hk : ∀ a : W.A, |a.val| ≤ K) (x : W.Word l) :
    |W.mix t x| ≤ l * (C * W.size l * K) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hh : ∑ i, |t i * (x i).val| ≤ ∑ _ : Fin l, C * W.size l * K := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul]
    exact mul_le_mul (hc i) (hk _) (abs_nonneg _) ((abs_nonneg _).trans (hc i))
  simpa [nsmul_eq_mul] using hh

end ThreeSensors.Degrees.Alphabet
