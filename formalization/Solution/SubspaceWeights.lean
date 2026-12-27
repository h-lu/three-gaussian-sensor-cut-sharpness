module

public import Solution.Weights
import Mathlib.Tactic.Module

/-! The subspace version of §5 for a linear kernel certificate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model
open Dimension

def subspaces (M : Model) : Geometry M M.Space where
  h U := finrank ℝ U
  zero := by simp
  mono := fun _ _ h => Nat.cast_le.mpr (Submodule.finrank_mono h)
  law := fun A B => by exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B
  grid := id
  dim _ := rfl
  join _ _ := rfl
  meet _ _ := rfl

variable {M : Model} {V : Sensor → M.Space} {a : Triple}

theorem subspace_lines (hV : ∀ i, V i ≤ M.U i) : M.subspaces.Lines V := by
  intro t
  refine ⟨core (V 0) (V 1) (V 2) ⊓ M.mixed (slope t),inf_le_left,inf_le_right,?_⟩
  rintro x ⟨hx,he⟩
  obtain ⟨b,hb,c,hc,h⟩ := Submodule.mem_sup.mp he
  let y := -b
  have hy : y ∈ V 1 := neg_mem hb
  have hxy : x + y ∈ V 2 := by
    unfold y
    rwa [← h,add_comm b c,add_assoc,add_neg_cancel,add_zero]
  let z := x + (t : ℝ) • y
  have hz : z ∈ M.mixed (slope t) := by
    apply M.pencil_le (c := (1,t)) (Submodule.subset_span (Set.mem_singleton _))
    exact ⟨⟨(x,y),hV 0 hx,hV 1 hy,hV 2 hxy⟩,by simp [pencil_apply,z]⟩
  have hy' := (V 1).smul_mem (t : ℝ) hy
  have hz' : z ∈ core (V 0) (V 1) (V 2) := by
    refine ⟨⟨Submodule.mem_sup.mpr ⟨_,hx,_,hy',rfl⟩,?_⟩,?_⟩
    · exact Submodule.mem_sup.mpr ⟨_,(V 0).smul_mem (1-(t : ℝ)) hx,_,
        (V 2).smul_mem (t : ℝ) hxy,by unfold z; module⟩
    · exact add_mem he (Submodule.mem_sup_left hy')
  exact Submodule.mem_sup.mpr ⟨z,⟨hz',hz⟩,_,neg_mem hy',add_neg_cancel_right _ _⟩

theorem subspace_gains (h : Disjoint (total (V 0) (V 1) (V 2)) M.B.range) :
    M.subspaces.Gains V 0 := by
  intro S
  let Y := total (V 0) (V 1) (V 2)
  have he := M.subspaces.law Y M.B.range
  rw [show Y ⊓ M.B.range = ⊥ from h.eq_bot,M.subspaces.zero,add_zero] at he
  simp only [Pi.zero_apply,Finset.sum_const_zero,add_zero]
  exact he.symm.trans_le (M.subspaces.mono (sup_le_sup_left le_sup_left _))

theorem program_of_subspaces (ha : 0 ≤ a) (hV : ∀ i, V i ≤ M.U i)
    (h : Disjoint (total (V 0) (V 1) (V 2)) M.B.range)
    (hD : ∀ i, (finrank ℝ (M.U i) : ℝ) - a i ≤ finrank ℝ (V i)) : a ∈ M.program := by
  exact M.subspaces.program V ha le_rfl hV (subspace_lines hV)
    (fun i => (hD i).trans_eq (add_zero _).symm) (subspace_gains h)

end ThreeSensors.Model
