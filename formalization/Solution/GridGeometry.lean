module

public import Solution.Classes

/-! Embedding real subspaces into the lattice of stable uncertainties. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
namespace Series

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (s : World) (P Q : Submodule ℝ E)

theorem grid_sup_ent : ((grid s P).plus (grid s Q)).ent = finrank ℝ ↥(P ⊔ Q) := by
  let T := (full s P).prod (full s Q)
  have he : T.ent = finrank ℝ (P × Q) := by
    rw [finrank_prod,Nat.cast_add]
    simp [T,ent_prod]
  have h := T.full_rank he (P.subtype.coprod Q.subtype)
  rw [← Submodule.sup_eq_range] at h
  exact h

theorem grid_sup : ((grid s P).plus (grid s Q)).Same (grid s (P ⊔ Q)) :=
  ((grid_mono s le_sup_left).plus (grid_mono s le_sup_right)).same
    (by rw [ent_grid,grid_sup_ent])

theorem grid_inf : ((grid s P).meet (grid s Q)).Same (grid s (P ⊓ Q)) := by
  apply Same.symm
  apply ((grid_mono s inf_le_left).meet (grid_mono s inf_le_right)).same
  have h := meet_law (grid s P) (grid_stable s Q)
  rw [grid_sup_ent,ent_grid,ent_grid] at h
  rw [ent_grid]
  have he : (finrank ℝ ↥(P ⊔ Q) : ℝ) + finrank ℝ ↥(P ⊓ Q) = finrank ℝ P + finrank ℝ Q := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq P Q
  linarith

end Series
namespace Uncertainty
open Series

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (s : World) (P Q : Submodule ℝ E)

def space := of (grid s P) (grid_stable s P)

@[simp] theorem dim_space : (space s P).dim = finrank ℝ P := by
  rw [space,dim_of,ent_grid]

theorem space_sup : space s (P ⊔ Q) = space s P ⊔ space s Q := by
  rw [space,space,space,sup_of,eq_comm,of_eq]
  exact grid_sup s P Q

theorem space_inf : space s (P ⊓ Q) = space s P ⊓ space s Q := by
  rw [space,space,space,inf_of,eq_comm,of_eq]
  exact grid_inf s P Q

def geometry (M : Model) : Geometry M (Uncertainty s M.EquationSpace) where
  toDimension := dimension s M.EquationSpace
  grid := space s
  dim := dim_space s
  join := space_sup s
  meet := space_inf s

end Uncertainty
end ThreeSensors.Asymp
