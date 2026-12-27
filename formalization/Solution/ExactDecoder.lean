module

public import Solution.RoundTarget

/-! Factor each target coordinate through the exact joint report on
the domain. The resulting rational linear forms have fixed denominators. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable {M : Model} {K : FieldOfData} {l : ℕ} {a : Triple}

def batchDomain (M : Model) (K : FieldOfData) (l : ℕ) : Submodule K (Batch M K l) where
  carrier := {w | ∀ j, layer w j ∈ domain M K}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hx hy j => add_mem (hx j) (hy j)
  smul_mem' := fun c _ hx j => (domain M K).smul_mem c (hx j)

def splitLayer (M : Model) (K : FieldOfData) (j : Fin l) :
    Batch M K l →ₗ[ℚ] Data M K where
  toFun w := layer w j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace Exact
variable (e : Exact M K l a)

abbrev Reports := (i : Sensor) → Fin (e.size i) → ℚ

def reports : Batch M K l →ₗ[ℚ] e.Reports := LinearMap.piMap e.send

def allWhole (z : e.Reports) : Prop := ∀ i j, Whole (z i j)

theorem reports_grid : Grid e.allWhole :=
  Grid.pi (V := fun i => Fin (e.size i) → ℚ) (P := fun _ v => ∀ j, Whole (v j))
    fun i => Grid.pi (V := fun _ : Fin (e.size i) => ℚ) (P := fun _ => Whole) fun _ => whole_grid

theorem kernel {w : Batch M K l} (hw : w ∈ batchDomain M K l) (hz : e.reports w = 0) :
    ∀ j, target M K (layer w j) = 0 := by
  have he := e.recover w (fun j => target M K (layer w j))
    (fun j => solution_target (hw j)) (fun i => congrFun hz i)
  exact fun j => congrFun he j

variable [FiniteDimensional ℚ K]

abbrev Index (M : Model) (K : FieldOfData) (l : ℕ) := Fin l × Fin M.s × Deg K

def fieldRow (b : Index M K l) : Batch M K l →ₗ[ℚ] ℚ :=
  (form (targetRow M K b.2.1) b.2.2).comp (splitLayer M K b.1)

theorem decoder :
    ∃ f : Index M K l → e.Reports →ₗ[ℚ] ℚ,
      ∀ b, ∀ w ∈ batchDomain M K l, f b (e.reports w) = fieldRow b w := by
  have ht (b : Index M K l) : ∃ f : e.Reports →ₗ[ℚ] ℚ,
      ∀ w ∈ batchDomain M K l, f (e.reports w) = fieldRow b w := by
    have hk (w) (hw : w ∈ batchDomain M K l) (hz : e.reports w = 0) : fieldRow b w = 0 := by
      change dual K (target M K (layer w b.1) b.2.1) b.2.2 = 0
      rw [e.kernel hw hz,Pi.zero_apply,map_zero]
      rfl
    obtain ⟨f,_,hf⟩ := factor_on (f := e.reports) (g := fieldRow b)
      (P := (batchDomain M K l).restrictScalars ℚ) (U := ⊤) hk (by simp)
    exact ⟨f,hf⟩
  exact ⟨fun b => (ht b).choose,fun b => (ht b).choose_spec⟩

end Exact
end ThreeSensors.FieldCode
