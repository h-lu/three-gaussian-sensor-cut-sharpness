module

public import Solution.ListAction

/-! The lists produce stable labeled local draws that absorb the
prescribed kernel readings whenever those readings are visible shifts. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp

namespace Label
variable {s : World} {U : Sample s} {T A L : Label U}

theorem h_le_given (he : L.h A = 0) (T : Label U) : T.h A ≤ T.h L := by
  simpa only [he,zero_add] using T.transfer L A

theorem h_loss (h : T ≤ L) : T.h L = T.H - L.H := by
  rw [h_eq,inf_eq_left.mpr h]

theorem h_le_loss (h : T ≤ L) (he : L.h A = 0) : T.h A ≤ T.H - L.H :=
  (h_le_given he T).trans_eq (h_loss h)

end Label

namespace Series
variable {s : World} {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (X : Series s E)

theorem H_mem {V : Submodule ℝ E} (h : ∀ i t, X.X i t ∈ V) :
    X.value.H ≤ finrank ℝ V :=
  ((X.tagged ⊤).below_grid_of_mem h).mono.trans_eq (ent_grid s V)

end Series

namespace Setting.Lists
open Series
variable {M : Model} {a : Triple} {P : Setting M a} {j : Sensor}
    {R : Finset (Submodule ℝ M.X)} (L : P.Lists j R)

def Z := (P.localGrid j).tagged (P.reads j L.D (P.localGrid j).X)

theorem mem (i : Stage) (t : L.Z.sample.I i) : L.Z.X i t ∈ M.visible a j :=
  ((full P.W (M.visible a j)).X i t).property

theorem full_value : L.Z.value.H = finrank ℝ (M.visible a j) := ent_grid _ _

theorem determined : L.Z.value ≤ L.Z.lab := P.ker_reads _ _ _

theorem entropy : L.Z.ent = finrank ℝ (M.visible a j) - L.Z.lab.H := by
  rw [ent,Label.h_loss L.determined,L.full_value]

theorem predicted : P.Predictable j L.D L.Z.X L.Z.lab := L.local_test

theorem absorbs (Y : Series P.W (Vec (M.m j))) (hy : ∀ i t, Y.X i t ∈ M.visible a j)
    (ht : P.Predictable j L.D Y.X Y.lab) : Y.Below L.Z := by
  have hl := P.sumReads_lower j L.D L.Z.X Y.X Y.ctrl.small
  have hp := P.sumReads_predict j L.D L.Z.X Y.X L.Z.ctrl Y.ctrl L.mem hy L.predicted ht
  have hv : (L.Z.plus Y).value ≤ P.sumReads j L.D L.Z.X Y.X :=
    P.ker_reads j L.D (L.Z.plus Y).X
  have hb := (L.Z.plus Y).H_mem (V := M.visible a j)
    (fun i t => (M.visible a j).add_mem (L.mem i t.1) (hy i t.2))
  apply below_of_le
  rw [plus_comm,L.entropy]
  exact (Label.h_le_loss hv hp).trans (sub_le_sub hb hl)

theorem stable : L.Z.Stable := L.absorbs L.Z L.mem L.predicted

theorem absorbs_kernel {r : Submodule ℝ M.X} (hr : r ∈ R)
    (h : r.map (M.reading j) ≤ M.visible a j) :
    (P.kernelLocal j r).Below L.Z :=
  L.absorbs _ (fun i t => h ⟨_,((full P.W r).X i t).property,rfl⟩) (L.kernel_test r hr)

end Setting.Lists
end ThreeSensors.Asymp
