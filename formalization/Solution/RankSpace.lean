module

public import Solution.DimensionTest
import Mathlib.Tactic.FinCases

/-! The unprojected test space, its dimension, and the constraints inherited
from the full subspaces of the equation space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model
variable (M : Model)

abbrev Space (M : Model) := Submodule ℝ M.EquationSpace

def testSpace (J : Finset Block) (E : Plane) : M.Space :=
  M.B.range ⊔ (M.mixed E ⊔ ⨆ S ∈ J, M.common S)

theorem test_dim (J : Finset Block) (E : Plane) :
    finrank ℝ (M.testSpace J E) = finrank ℝ M.B.range + M.quotientRank J E := by
  let W := M.mixed E ⊔ ⨆ S ∈ J, M.common S
  have h := rank_on M.D W
  rw [M.ker_D,inf_comm] at h
  change finrank ℝ ↥(M.B.range ⊔ W) = _ + finrank ℝ (W.map M.D)
  have h' := Submodule.finrank_sup_add_finrank_inf_eq M.B.range W
  omega

variable {J : Finset Block} {E : Plane}

theorem common_test {S : Block} (hs : S ∈ J) : M.common S ≤ M.testSpace J E :=
  le_sup_of_le_right (le_sup_of_le_right (le_iSup₂ (f := fun T (_ : T ∈ J) => M.common T) S hs))

theorem common_pair (i j : Sensor) : M.common (Block.pair i j) = M.U i ⊓ M.U j := by
  ext x
  simp [common,Submodule.mem_iInf]

theorem common_all : M.common Block.all = M.U 0 ⊓ M.U 1 ⊓ M.U 2 := by
  ext x
  simp only [common,Block.all_val,Submodule.mem_iInf,Finset.mem_univ,forall_true_left,
    Submodule.mem_inf]
  exact ⟨fun h => ⟨⟨h 0,h 1⟩,h 2⟩,fun h i => by fin_cases i <;>
    first | exact h.1.1 | exact h.1.2 | exact h.2⟩

def spaceSum (S : Finset Sensor) : M.Space := ⨆ i ∈ S, M.U i

def selected (J : Finset Block) : Finset Sensor :=
  Finset.univ.filter (fun i => Block.single i ∈ J)

theorem selected_le : M.B.range ⊔ M.spaceSum (selected J) ≤ M.testSpace J E := by
  refine sup_le le_sup_left (iSup₂_le fun i hi => ?_)
  rw [← M.common_single i]
  exact M.common_test (Finset.mem_filter.mp hi).2

theorem sum_selected (δ : Triple) : ∑ S ∈ J, singles δ S = ∑ i ∈ selected J, δ i := by
  unfold singles selected
  rw [Finset.sum_comm,Finset.sum_filter]
  simp

open Dimension

theorem part_mixed_left (hE : ((1,0) : ℚ × ℚ) ∈ E) :
    part (M.U 0) (M.U 1) (M.U 2) ≤ M.mixed E := by
  rintro x ⟨hx,he⟩
  obtain ⟨y,hy,z,hz,h⟩ := Submodule.mem_sup.mp he
  have hxy : x + -y ∈ M.U 2 := by rwa [← h,add_comm y z,add_assoc,add_neg_cancel,add_zero]
  apply M.pencil_le hE
  exact ⟨⟨(x,-y),hx,neg_mem hy,hxy⟩,by simp [pencil_apply]⟩

theorem part_mixed_right (hE : ((0,1) : ℚ × ℚ) ∈ E) :
    part (M.U 1) (M.U 0) (M.U 2) ≤ M.mixed E := by
  rintro y ⟨hy,he⟩
  obtain ⟨x,hx,z,hz,h⟩ := Submodule.mem_sup.mp he
  have hxy : -x + y ∈ M.U 2 := by rwa [← h,← add_assoc,neg_add_cancel,zero_add]
  apply M.pencil_le hE
  exact ⟨⟨(-x,y),neg_mem hx,hy,hxy⟩,by simp [pencil_apply]⟩

end ThreeSensors.Model
