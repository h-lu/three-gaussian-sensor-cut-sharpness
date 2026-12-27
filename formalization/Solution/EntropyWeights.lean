module

public import Solution.EntropyLines

/-! The eight-weight program from stable uncertainties with projected
gains, including simultaneous compensation of all singleton deficits. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
open Series Uncertainty

variable {M : Model} {s : World}

def total (Y : Sensor → Series s M.EquationSpace) := ((Y 0).plus (Y 1)).plus (Y 2)

theorem combine_projection (X : Series s M.EquationSpace) (P : M.Space) :
    (X.plus (grid s (M.B.range ⊔ P))).ent =
    ((X.map M.D).plus (grid s (P.map M.D))).ent + finrank ℝ M.B.range := by
  have h₁ := grid_sup s M.B.range P
  have h₂ := h₁.1.replace X
  have h₃ := h₁.2.replace X
  rw [plus_comm,← le_antisymm h₂ h₃,plus_comm _ X,← plus_assoc,plus_swap,
    plus_grid_ker _ M.ker_D,map_plus]
  congr 1
  have h := grid_map s P M.D
  rw [plus_comm,plus_comm (X.map _)]
  exact le_antisymm (h.1.replace _) (h.2.replace _)

theorem entropy_program {a δ : Triple} (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (Y : Sensor → Series s M.EquationSpace) (hy : ∀ i, (Y i).Stable)
    (hu : ∀ i, (Y i).Below (grid s (M.U i)))
    (hl : ∀ i, (finrank ℝ (M.U i) : ℝ) - a i ≤ (Y i).ent + δ i)
    (hg : ∀ J : Finset Sensor, (total (M := M) Y).ent + ∑ i ∈ J, δ i ≤
      (((total (M := M) Y).map M.D).plus (grid s ((M.spaceSum J).map M.D))).ent) :
    a ∈ M.program := by
  let V i := of (Y i) (hy i)
  have hv (i) : V i ≤ (geometry s M).grid (M.U i) :=
    (of_le (hy := grid_stable s (M.U i))).mpr (hu i)
  refine (geometry s M).program V ha hd hv (entropy_lines Y hy hu) (fun i => ?_) ?_
  · change _ ≤ (of (Y i) (hy i)).dim + δ i
    rw [dim_of]
    exact hl i
  intro J
  change (Dimension.total (V 0) (V 1) (V 2)).dim + finrank ℝ M.B.range + ∑ i ∈ J, δ i ≤
    (Dimension.total (V 0) (V 1) (V 2) ⊔ space s (M.B.range ⊔ M.spaceSum J)).dim
  unfold Dimension.total V space
  rw [sup_of,sup_of,dim_of,sup_of,dim_of,combine_projection (M := M)]
  rw [add_right_comm]
  exact add_le_add (hg J) le_rfl

end ThreeSensors.Asymp
