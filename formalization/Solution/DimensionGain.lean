module

public import Solution.Dimension

/-! Charge each selected block by the increment of the dimension inside the
test space R. In the mixed step R may contain just one rational direction. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Dimension
variable {L : Type*} [Lattice L] [OrderBot L] (D : Dimension L)
  {A B C R Z : L} {J : Finset Block} {S : Block}

theorem increment (h₁ : A ≤ B) (h₂ : Z ≤ B) (h₃ : Z ≤ R) :
    D.h (A ⊔ Z) - D.h A ≤ D.h (B ⊓ R) - D.h (A ⊓ R) := by
  have hd := D.diminish (show A ⊓ R ≤ A from inf_le_left) Z
  have ht := D.mono (sup_le (inf_le_inf_right R h₁) (le_inf h₂ h₃))
  linarith

theorem take_increment (h₁ : A ≤ B) (h₂ : Z ≤ B) (h₃ : S ∈ J → Z ≤ R) :
    Block.take J S (D.h (A ⊔ Z) - D.h A) ≤ D.h (B ⊓ R) - D.h (A ⊓ R) := by
  unfold Block.take
  split
  · exact D.increment h₁ h₂ (h₃ ‹_›)
  · exact sub_nonneg.mpr (D.mono (inf_le_inf_right _ h₁))

theorem take_single (hA : A ≤ B) (h : S ∈ J → Z ≤ R) :
    Block.take J S (D.h (B ⊔ Z) - D.h B) ≤ D.h ((A ⊔ Z) ⊓ R) - D.h (A ⊓ R) := by
  apply le_trans _ (D.take_increment le_sup_left le_sup_right h)
  unfold Block.take
  split
  · exact D.diminish hA _
  · exact le_rfl

theorem take_pairs (ht : Block.all ∈ J → triple A B C ≤ R)
    (hp : Block.pair 0 1 ∈ J → A ⊓ B ≤ R) (hq : Block.pair 0 2 ∈ J → A ⊓ C ≤ R)
    (hr : Block.pair 1 2 ∈ J → B ⊓ C ≤ R) :
    Block.take J Block.all (D.h (triple A B C)) +
    Block.take J (Block.pair 0 1) (D.h (A ⊓ B) - D.h (triple A B C)) +
    Block.take J (Block.pair 0 2) (D.h (A ⊓ C) - D.h (triple A B C)) +
    Block.take J (Block.pair 1 2) (D.h (B ⊓ C) - D.h (triple A B C)) ≤
    D.h (pairs A B C ⊓ R) := by
  have h₀ := D.take_increment bot_le le_rfl ht
  rw [bot_sup_eq,D.zero,sub_zero,bot_inf_eq,D.zero,sub_zero] at h₀
  have h₁ := D.take_increment (triple_le01 A B C) le_rfl hp
  rw [sup_eq_right.mpr (triple_le01 A B C)] at h₁
  have h₂ := D.take_increment (show A ⊓ B ≤ A ⊓ B ⊔ A ⊓ C from le_sup_left) le_sup_right hq
  have h₃ := D.take_increment (show A ⊓ B ⊔ A ⊓ C ≤ pairs A B C from le_sup_left) le_sup_right hr
  have he := D.law (A ⊓ B) (A ⊓ C)
  have he' := D.law (A ⊓ B ⊔ A ⊓ C) (B ⊓ C)
  rw [inf01_02] at he
  rw [inf01_02_12] at he'
  rw [show D.h (A ⊓ B ⊔ A ⊓ C) - D.h (A ⊓ B) =
    D.h (A ⊓ C) - D.h (triple A B C) by linarith] at h₂
  rw [show D.h (A ⊓ B ⊔ A ⊓ C ⊔ B ⊓ C) - D.h (A ⊓ B ⊔ A ⊓ C) =
    D.h (B ⊓ C) - D.h (triple A B C) by linarith] at h₃
  linarith

theorem star_line (hc : Z ≤ core A B C) (hr : Z ≤ R) (hp : part A B C ≤ Z ⊔ B) :
    D.star A B C ≤ D.h (core A B C ⊓ R) - D.h (pairs A B C ⊓ R) := by
  have hl : pairs A B C ≤ B ⊔ (A ⊓ C) := sup_le (sup_le
    (inf_le_right.trans le_sup_left) le_sup_right) (inf_le_left.trans le_sup_left)
  apply le_trans _ (D.increment (pairs_le_core _ _ _) hc hr)
  apply le_trans _ (D.diminish hl Z)
  have hu : part A B C ⊔ B ≤ B ⊔ (A ⊓ C) ⊔ Z := sup_le
    (hp.trans (sup_le le_sup_right (le_sup_left.trans le_sup_left)))
    (le_sup_left.trans le_sup_left)
  have h₁ := D.law (part A B C) B
  have h₂ := D.law B (A ⊓ C)
  rw [show part A B C ⊓ B = A ⊓ B from le_antisymm
    (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
    (le_inf (inf_le_inf_left _ le_sup_left) inf_le_right)] at h₁
  rw [show B ⊓ (A ⊓ C) = triple A B C by rw [triple,inf_comm A B,inf_assoc]] at h₂
  unfold star
  linarith [D.mono hu,D.law B C,D.h_part A B C]

theorem star_vertical (hp : part B A C ≤ R) :
    D.star A B C ≤ D.h (core A B C ⊓ R) - D.h (pairs A B C ⊓ R) := by
  have he := D.star_line (part_le_core B A C) hp le_sup_left
  rw [D.star_swap A B C,show core B A C = core A B C by
    unfold core; rw [sup_comm B A,inf_assoc,inf_comm (B ⊔ C),← inf_assoc],
    show pairs B A C = pairs A B C by
      unfold pairs; rw [inf_comm B A,sup_assoc,sup_comm (B ⊓ C),← sup_assoc]] at he
  exact he

theorem star_plane (h₁ : part A B C ≤ R) (h₂ : part B A C ≤ R) :
    2 * D.star A B C ≤ D.h (core A B C ⊓ R) - D.h (pairs A B C ⊓ R) := by
  have he := D.law (part A B C) (part B A C)
  rw [show part A B C ⊓ part B A C = A ⊓ B from le_antisymm
    (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
    (le_inf (inf_le_inf_left _ le_sup_left)
      (le_inf inf_le_right (inf_le_left.trans le_sup_left)))] at he
  have hu := D.h_part B A C
  rw [show total B A C = total A B C by unfold total; rw [sup_comm B A]] at hu
  have ht := D.mono (le_inf (sup_le (part_le_core A B C) (part_le_core' A B C)) (sup_le h₁ h₂))
  have hn := D.mono (show pairs A B C ⊓ R ≤ pairs A B C from inf_le_left)
  unfold star
  linarith [D.h_pairs A B C,D.h_part A B C,D.law A C,D.law B C]

end ThreeSensors.Dimension
