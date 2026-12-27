module

public import Solution.EntropyRules

/-! Word-length bounds for actual prefix-free outputs, list decoding and
a version of Fano's inequality with a nonnegative error penalty. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real InformationTheory
namespace ThreeSensors.FD

variable {I : Type} [Fintype I] [Nonempty I] (P L : Setoid I)

theorem h_word {A : Set Word} (hp : IsPrefixFree A) (hn : [] ∉ A)
    {w : I → Word} (hw : ∀ i, w i ∈ A) :
    h (Setoid.ker w) L ≤ log 2 * avg (fun i => (w i).length) := by
  classical
  rw [← avg_mul]
  refine h_test _ _ _ fun i T _ hd => ?_
  have hsub : (T.image w : Set Word) ⊆ A := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact hw j
  have ht := kraft hp hn hsub
  rw [Finset.sum_image (show Set.InjOn w T from fun j hj k hk e => hd j hj k hk e)] at ht
  simpa only [mass_eq,neg_mul] using ht

theorem H_word {A : Set Word} (hp : IsPrefixFree A) (hn : [] ∉ A)
    {w : I → Word} (hw : ∀ i, w i ∈ A) :
    H (Setoid.ker w) ≤ log 2 * avg (fun i => (w i).length) := by
  simpa using h_word ⊤ hp hn hw

omit [Nonempty I] [Fintype I] in
theorem sum_exp_le {T : Finset I} {k c : ℝ} (ht : (T.card : ℝ) ≤ exp k)
    {f : I → ℝ} (hle : ∀ i ∈ T, k + c ≤ f i) :
    ∑ i ∈ T, exp (-f i) ≤ exp (-c) := by
  calc
    _ ≤ ∑ _i ∈ T, exp (-(k+c)) :=
      Finset.sum_le_sum fun i hi => exp_le_exp.mpr (neg_le_neg (hle i hi))
    _ = T.card * exp (-(k+c)) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ exp k * exp (-(k+c)) := mul_le_mul_of_nonneg_right ht (exp_pos _).le
    _ = exp (-c) := by rw [← exp_add,show k + -(k+c) = -c by ring]

theorem h_list {k : ℝ}
    (ht : ∀ i, ∀ T ⊆ cell L i, Distinct P T → (T.card : ℝ) ≤ exp k) :
    h P L ≤ k := by
  refine (h_test P L (fun _ => k) ?_).trans_eq (avg_const _)
  intro i T hs hd
  simpa using sum_exp_le (f := fun _ => k) (c := 0) (ht i T hs hd) (by simp)

theorem h_fano_list {k : ℝ} (hk : 0 ≤ k) {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i, ∀ T ⊆ cell L i, Distinct P T → (∀ j ∈ T, p j < 1) →
      (T.card : ℝ) ≤ exp k) :
    h P L ≤ k + log 2 + avg p * log (Fintype.card I) := by
  classical
  let n : ℝ := Fintype.card I
  have hn : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos (α := I)
  have hl := log_nonneg hn
  let f i := k + log 2 + p i * log n
  have he : avg f = k + log 2 + avg p * log n := by
    unfold f
    rw [avg_add,avg_const,avg_mul']
  refine (h_test P L f ?_).trans_eq he
  intro i T hs hd
  rw [← Finset.sum_filter_add_sum_filter_not T (fun j => p j < 1)]
  have he' : exp (-log 2) + exp (-log 2) = 1 := by
    rw [exp_neg,exp_log (by norm_num)]
    norm_num
  apply le_trans _ he'.le
  apply add_le_add
  · have su := T.filter_subset (fun j => p j < 1)
    apply sum_exp_le (ht i _ (su.trans hs) (fun j hj l hl' =>
      hd j (su hj) l (su hl')) (fun j hj => (Finset.mem_filter.mp hj).2))
    exact fun j _ => le_add_of_nonneg_right (mul_nonneg (hp j) hl)
  · apply sum_exp_le (k := log n)
    · rw [exp_log (zero_lt_one.trans_le hn)]
      exact Nat.cast_le.mpr (Finset.card_le_univ _)
    intro j hj
    have hu : 1 ≤ p j := le_of_not_gt (Finset.mem_filter.mp hj).2
    unfold f
    linarith [mul_le_mul_of_nonneg_right hu hl]

theorem h_fano {p : I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i j, L i j → p i < 1 → p j < 1 → P i j) :
    h P L ≤ log 2 + avg p * log (Fintype.card I) := by
  rw [← zero_add (log 2)]
  apply h_fano_list P L le_rfl hp
  intro i T hs hd hg
  rw [exp_zero]
  exact_mod_cast Finset.card_le_one.mpr (fun j hj k hk =>
    hd j hj k hk (ht j k (L.trans' (L.symm' ((mem_cell _).mp (hs hj)))
      ((mem_cell _).mp (hs hk))) (hg j hj) (hg k hk)))

end ThreeSensors.FD
