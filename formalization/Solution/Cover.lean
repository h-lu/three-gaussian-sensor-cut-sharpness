module

public import Solution.Quantizer

/-! Cover the entire finite box by translates. A union bound on missed points
costs a logarithmic factor in the number of translates, absorbed in the
arbitrarily small slack of the general real construction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors

theorem miss_bound {B T Z l N : ℕ} (hB : B ≤ 2^l) (hT : 0 < T) (hZ : Z ≤ T)
    (hN : (l+1)*T ≤ N*Z) : B * (T-Z)^N < T^N := by
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  have hh : (T : ℝ) - Z ≤ exp (-(Z : ℝ)/T) * T := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(Z:ℝ)/T)) ht.le
    rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at h
    exact le_trans (by linarith) h
  have hb : (B : ℝ) ≤ exp l := by
    rw [← mul_one (l : ℝ),Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast hB : (B : ℝ) ≤ 2^l)
      (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have he : (l : ℝ) + N * (-(Z : ℝ)/T) < 0 := by
    have h' : ((l:ℝ)+1) * T ≤ N * (Z:ℝ) := by exact_mod_cast hN
    rw [← mul_div_assoc,add_div' _ _ _ ht.ne']
    exact div_neg_of_neg_of_pos (by linarith) ht
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hZ,Nat.cast_pow]
  apply lt_of_le_of_lt (mul_le_mul hb
    (pow_le_pow_left₀ (sub_nonneg.mpr (by exact_mod_cast hZ)) hh N) (pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hZ)) _) (exp_pos _).le)
  rw [mul_pow,← Real.exp_nat_mul,← mul_assoc,← Real.exp_add]
  exact mul_lt_of_lt_one_left (by positivity) (Real.exp_lt_one_iff.mpr he)

variable {E : Type*} [AddCommGroup E]

theorem cover {B T Z : Finset E} (hB : B.Nonempty) (hZ : Z.Nonempty)
    (hT : ∀ x ∈ B, ∀ z ∈ Z, x-z ∈ T) {l N : ℕ} (hl : B.card ≤ 2^l)
    (hN : (l+1)*T.card ≤ N*Z.card) :
    ∃ C : Finset E, C.card ≤ N ∧ ∀ x ∈ B, ∃ t ∈ C, ∃ z ∈ Z, x = t + z := by
  classical
  let S (x : E) := Z.image fun z => x-z
  have hs (x : E) : (S x).card = Z.card :=
    Finset.card_image_of_injective _ (fun _ _ h => sub_right_injective h)
  have hsub (x) (hx : x ∈ B) : S x ⊆ T := Finset.image_subset_iff.mpr (hT x hx)
  obtain ⟨x,hx⟩ := hB
  have hz := Finset.card_le_card (hsub x hx)
  rw [hs] at hz
  let bad (x : E) := Fintype.piFinset (fun _ : Fin N => T \ S x)
  let samples := Fintype.piFinset (fun _ : Fin N => T)
  have hh : (B.biUnion bad).card < samples.card := by
    refine lt_of_le_of_lt Finset.card_biUnion_le ?_
    have he (x) (hx : x ∈ B) : (bad x).card = (T.card-Z.card)^N := by
      simp [bad,Finset.card_sdiff_of_subset (hsub x hx),hs]
    rw [Finset.sum_congr rfl he,Finset.sum_const,smul_eq_mul,Fintype.card_piFinset,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact miss_bound hl (hZ.card_pos.trans_le hz) hz hN
  obtain ⟨f,hf,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card hh
  refine ⟨Finset.univ.image f,Finset.card_image_le.trans (by simp),fun y hy => ?_⟩
  have hm : ∃ j, f j ∈ S y := by
    by_contra! hu
    exact hn (Finset.mem_biUnion.mpr ⟨y,hy,Fintype.mem_piFinset.mpr
      (fun j => Finset.mem_sdiff.mpr ⟨Fintype.mem_piFinset.mp hf j,hu j⟩)⟩)
  obtain ⟨j,hj⟩ := hm
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hj
  exact ⟨f j,Finset.mem_image_of_mem f (Finset.mem_univ j),z,hz,(sub_eq_iff_eq_add.mp he)⟩

end ThreeSensors
