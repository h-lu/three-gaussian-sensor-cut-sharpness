module

public import Solution.DimensionGain

/-! A lower bound on the part of the uncertainty captured by a rank test. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Dimension
variable {L : Type*} [Lattice L] [OrderBot L] (D : Dimension L)
  {A B C R : L} {J : Finset Block} {E : Plane}

theorem take_singles (hx : Block.single 0 ∈ J → A ≤ R) (hy : Block.single 1 ∈ J → B ≤ R)
    (hz : Block.single 2 ∈ J → C ≤ R) :
    Block.take J (Block.single 0) (D.h (total A B C) - D.h (B ⊔ C)) +
    Block.take J (Block.single 1) (D.h (total A B C) - D.h (A ⊔ C)) +
    Block.take J (Block.single 2) (D.h (total A B C) - D.h (A ⊔ B)) ≤
    D.h (total A B C ⊓ R) - D.h (core A B C ⊓ R) := by
  have h₁ := D.take_single (show core A B C ≤ B ⊔ C from inf_le_right) hx
  have h₂ := D.take_single (show core A B C ⊔ A ≤ A ⊔ C from sup_le
    (inf_le_left.trans inf_le_right) le_sup_left) hy
  have h₃ := D.take_single (show core A B C ⊔ A ⊔ B ≤ A ⊔ B from sup_le
    (sup_le (inf_le_left.trans inf_le_left) le_sup_left) le_sup_right) hz
  have ht : core A B C ⊔ A ⊔ B ⊔ C = total A B C := by
    rw [sup_assoc (core A B C),sup_assoc (core A B C)]
    exact sup_eq_right.mpr (core_le _ _ _)
  rw [ht] at h₃
  rw [show B ⊔ C ⊔ A = total A B C by rw [total,sup_comm _ A,sup_assoc]] at h₁
  rw [show A ⊔ C ⊔ B = total A B C by rw [total,sup_assoc,sup_comm C B,← sup_assoc]] at h₂
  unfold total at *
  linarith

/-- The three incidence statements about the rational pencil needed for a test. -/
structure Directions (A B C R : L) (E : Plane) : Prop where
  line : ∀ t : ℚ, E = slope t → ∃ Z : L, Z ≤ core A B C ∧ Z ≤ R ∧ part A B C ≤ Z ⊔ B
  vertical : E = ThreeSensors.vertical → part B A C ≤ R
  plane : E = ⊤ → part A B C ≤ R ∧ part B A C ≤ R

theorem take_star (h : Directions A B C R E) :
    (Module.finrank ℚ E : ℝ) * D.star A B C ≤
      D.h (core A B C ⊓ R) - D.h (pairs A B C ⊓ R) := by
  rcases plane_cases E with rfl|⟨t,rfl⟩|rfl|rfl
  · simp only [finrank_bot,Nat.cast_zero,zero_mul,sub_nonneg]
    exact D.mono (inf_le_inf_right _ (pairs_le_core _ _ _))
  · obtain ⟨Z,hc,hr,hp⟩ := h.line t rfl
    simpa using D.star_line hc hr hp
  · simpa using D.star_vertical (h.vertical rfl)
  · simpa using D.star_plane (h.plane rfl).1 (h.plane rfl).2

theorem test (h : Directions A B C R E)
    (ht : Block.all ∈ J → triple A B C ≤ R)
    (hp : Block.pair 0 1 ∈ J → A ⊓ B ≤ R) (hq : Block.pair 0 2 ∈ J → A ⊓ C ≤ R)
    (hr : Block.pair 1 2 ∈ J → B ⊓ C ≤ R)
    (hx : Block.single 0 ∈ J → A ≤ R) (hy : Block.single 1 ∈ J → B ≤ R)
    (hz : Block.single 2 ∈ J → C ≤ R) :
    (Module.finrank ℚ E : ℝ) * D.star A B C + ∑ S ∈ J, D.ordinary A B C S ≤
      D.h (total A B C ⊓ R) := by
  unfold ordinary
  rw [Block.sum_on]
  linarith [D.take_star h,D.take_singles hx hy hz,D.take_pairs ht hp hq hr]

end ThreeSensors.Dimension
