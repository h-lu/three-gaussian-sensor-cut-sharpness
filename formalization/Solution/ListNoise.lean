module

public import Solution.IndependentShift

/-! Prediction from a labeled local draw and its difference from the
actual reading. The two inputs can be dependent. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp.Setting.Lists
open Series
variable {M : Model} {a : Triple} {P : Setting M a} {j : Sensor}
  {R : Finset (Submodule ℝ M.X)} (L : P.Lists j R)
  {U : Sample P.W} {x z : ∀ i, U.I i → Vec (M.m j)}

theorem difference (hx : P.Controlled x) (hz : P.Controlled z)
    (hm : ∀ i t, x i t ∈ M.visible a j) (hn : ∀ i t, z i t ∈ M.visible a j) :
    (P.localLabel j x).h
      (P.reads j L.D z ⊓ Label.ker (fun i t => x i t - z i t)) = 0 := by
  let Y := L.Z
  let V := Y.sample
  let A := (⊥ : Label U).left V
  let Q : Label U := Label.ker (fun i t => x i t - z i t)
  let T : Label (U.prod V) := Label.ker (fun i t => z i t.1 + Y.X i t.2)
  let B := P.sumReads j L.D z Y.X
  let C := P.sumReads j L.D x Y.X
  have ht : T.H ≤ T.h A := by
    let Z : Series P.W (Vec (M.m j)) := ⟨U,z,hz,⊤⟩
    have he : T.h A = finrank ℝ (M.visible a j) :=
      (Label.h_const_add z Y.X).trans L.full_value
    exact ((Z.plus Y).H_mem (V := M.visible a j)
      (fun i t => (M.visible a j).add_mem (hn i t.1) (L.mem i t.2))).trans_eq he.symm
  have hc : T ⊓ Q.left V ≤ C := by
    refine le_trans ?_ (P.ker_reads j L.D (U := U.prod V) (fun i t => x i t.1 + Y.X i t.2))
    intro i _ t u h
    have h₁ : z i t.1 + Y.X i t.2 = z i u.1 + Y.X i u.2 := h.1
    have h₂ : x i t.1 - z i t.1 = x i u.1 - z i u.1 := h.2.1
    change x i t.1 + Y.X i t.2 = x i u.1 + Y.X i u.2
    calc
      _ = x i t.1 - z i t.1 + (z i t.1 + Y.X i t.2) := by abel
      _ = _ := by rw [h₁,h₂]; abel
  have hk : C.h (B ⊓ A) = 0 := P.sumReads_known j L.D x z Y.X hz hx
    (fun i t => (M.visible a j).sub_mem (hm i t) (hn i t)) L.predicted
  have hr : C.h (B ⊓ Q.left V) = 0 := Label.remove_independent
    (Label.left_le_prod bot_le V) ht (P.ker_reads _ _ _) hc hk
  refine le_antisymm ((Label.h_anti _ (P.reads_le j L.D x L.zero)).trans ?_)
    (Label.nonneg _ _)
  rw [← P.sumReads_h j L.D x z Y.X Y.ctrl.small Q (fun _ => rfl)]
  exact (Label.h_mono _ inf_le_left).trans_eq hr

end ThreeSensors.Asymp.Setting.Lists
