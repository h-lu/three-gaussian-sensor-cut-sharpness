module

public import Solution.Blocks
import Mathlib.Tactic.FinCases

/-! The valuation computation in §5. It will apply equally to linear
subspaces and to equivalence classes of stable conditional uncertainties. -/
@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ThreeSensors

structure Dimension (L : Type*) [Lattice L] [OrderBot L] where
  h : L → ℝ
  zero : h ⊥ = 0
  mono : Monotone h
  law : ∀ A B, h (A ⊔ B) + h (A ⊓ B) = h A + h B

namespace Dimension
variable {L : Type*} [Lattice L] [OrderBot L] (D : Dimension L)
variable (A B C : L)

theorem nonneg : 0 ≤ D.h A := D.zero.symm.trans_le (D.mono bot_le)

theorem diminish {A B : L} (hle : A ≤ B) (Z : L) :
    D.h (B ⊔ Z) - D.h B ≤ D.h (A ⊔ Z) - D.h A := by
  linarith [D.law A Z,D.law B Z,D.mono (inf_le_inf_right Z hle)]

def total := A ⊔ B ⊔ C
def triple := A ⊓ B ⊓ C
def pairs := A ⊓ B ⊔ A ⊓ C ⊔ B ⊓ C
def core := (A ⊔ B) ⊓ (A ⊔ C) ⊓ (B ⊔ C)
def part := A ⊓ (B ⊔ C)

section
omit [OrderBot L]
theorem part_le_core : part A B C ≤ core A B C :=
  le_inf (le_inf (inf_le_left.trans le_sup_left) (inf_le_left.trans le_sup_left)) inf_le_right

theorem part_le_core' : part B A C ≤ core A B C :=
  le_inf (le_inf (inf_le_left.trans le_sup_right) inf_le_right) (inf_le_left.trans le_sup_left)

theorem pairs_le_core : pairs A B C ≤ core A B C := by
  apply sup_le
  · refine le_trans ?_ (part_le_core A B C)
    exact sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  · exact le_trans (inf_le_inf_left _ le_sup_right) (part_le_core' A B C)

theorem core_le : core A B C ≤ total A B C :=
  (inf_le_left.trans inf_le_left).trans le_sup_left

theorem triple_le01 : triple A B C ≤ A ⊓ B := inf_le_left
theorem triple_le02 : triple A B C ≤ A ⊓ C := le_inf (inf_le_left.trans inf_le_left) inf_le_right
theorem triple_le12 : triple A B C ≤ B ⊓ C := le_inf (inf_le_left.trans inf_le_right) inf_le_right

end
theorem h_part : D.h (part A B C) = D.h A + D.h (B ⊔ C) - D.h (total A B C) := by
  unfold part total
  rw [sup_assoc]
  linarith [D.law A (B ⊔ C)]

section
omit [OrderBot L]
theorem inf01_02 : A ⊓ B ⊓ (A ⊓ C) = triple A B C := by
  exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
    (le_inf (triple_le01 A B C) (triple_le02 A B C))

theorem inf01_02_12 : (A ⊓ B ⊔ A ⊓ C) ⊓ (B ⊓ C) = triple A B C := by
  refine le_antisymm ?_ (le_inf ((triple_le01 A B C).trans le_sup_left) (triple_le12 A B C))
  rw [triple,inf_assoc]
  exact le_inf (inf_le_left.trans (sup_le inf_le_left inf_le_left)) inf_le_right

end
theorem h_pairs : D.h (pairs A B C) =
    D.h (A ⊓ B) + D.h (A ⊓ C) + D.h (B ⊓ C) - 2 * D.h (triple A B C) := by
  have h₁ := D.law (A ⊓ B) (A ⊓ C)
  have h₂ := D.law (A ⊓ B ⊔ A ⊓ C) (B ⊓ C)
  rw [inf01_02] at h₁
  rw [inf01_02_12] at h₂
  unfold pairs
  linarith

/-- The extra weight of the indecomposable two-dimensional configuration. -/
def star := D.h A + D.h B + D.h C - D.h (total A B C) -
  D.h (A ⊓ B) - D.h (A ⊓ C) - D.h (B ⊓ C) + D.h (triple A B C)

theorem star_swap : D.star B A C = D.star A B C := by
  unfold star total triple
  rw [inf_comm B A,sup_comm B A]
  ring

theorem star_nonneg : 0 ≤ D.star A B C := by
  have hl : A ⊓ B ⊔ A ⊓ C ≤ part A B C :=
    sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)
  have h := D.law (A ⊓ B) (A ⊓ C)
  rw [inf01_02] at h
  unfold star
  linarith [D.mono hl,D.h_part A B C,D.law B C]

def ordinary := Block.weights (D.h (triple A B C))
  (D.h (A ⊓ B) - D.h (triple A B C)) (D.h (A ⊓ C) - D.h (triple A B C))
  (D.h (B ⊓ C) - D.h (triple A B C)) (D.h (total A B C) - D.h (B ⊔ C))
  (D.h (total A B C) - D.h (A ⊔ C)) (D.h (total A B C) - D.h (A ⊔ B))

theorem ordinary_nonneg : 0 ≤ D.ordinary A B C := by
  intro S
  change 0 ≤ D.ordinary A B C S
  rcases Block.enum S with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [ordinary,
    Block.w_all,Block.w01,Block.w02,Block.w12,Block.w0,Block.w1,Block.w2,sub_nonneg]
  · exact D.nonneg _
  · exact D.mono (triple_le01 _ _ _)
  · exact D.mono (triple_le02 _ _ _)
  · exact D.mono (triple_le12 _ _ _)
  · exact D.mono (sup_le_sup_right le_sup_right _)
  · exact D.mono (sup_le_sup_right le_sup_left _)
  · exact D.mono le_sup_left

theorem local_count (V : Sensor → L) (i : Sensor) :
    D.star (V 0) (V 1) (V 2) + incident (D.ordinary (V 0) (V 1) (V 2)) i = D.h (V i) := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl|rfl|rfl <;> simp only [ordinary,star,
    Block.incident0,Block.incident1,Block.incident2] <;>
    linarith [D.law (V 0) (V 1),D.law (V 0) (V 2),D.law (V 1) (V 2)]

end Dimension
end ThreeSensors
