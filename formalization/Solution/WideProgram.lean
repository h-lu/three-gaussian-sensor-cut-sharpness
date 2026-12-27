module

public import Solution.ProjectionGains

/-! From local uncertainties with a common kernel draw to all the
eight-weight inequalities, including the rational pencil. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
open Series

variable {M : Model} {a : Triple} {P : Setting M a}
  {R : Finset (Submodule ℝ M.X)} {L : ∀ j, P.Lists j R} {W : Locals P}

theorem Wide.program (h : Wide L W) : a ∈ M.program := by
  let Y := fun j => (W j).map (M.localA j)
  apply entropy_program (M := M) (Model.cuts_nonneg P.minimal.1)
    (Setting.deficit_nonneg L) Y (fun j => (h.stable j).map _)
    (fun j => below_grid_of_mem _ fun _ _ => M.localA_mem _ _)
  · intro j
    have hd := (M.localA j).finrank_range_add_finrank_ker
    rw [Model.range_localA,finrank_vec] at hd
    have he : (finrank ℝ (M.U j) : ℝ) + finrank ℝ (M.localA j).ker = M.m j := by
      exact_mod_cast hd
    unfold Y
    linarith only [he,(W j).fiber (M.localA j),h.dim j]
  intro J
  have ht : (pack W).map M.A = total (M := M) Y := pack_linear W M.A
  rw [← ht,map_map]
  exact Setting.projection_gain h J

end ThreeSensors.Asymp
