module

public import Solution.UnionBound
public import Solution.Factor
public import Solution.SelectMaps

/-! A common Euclidean parameter space for each occurrence. Ordinary
occurrences supply (u,0) and mixed occurrences supply the full pair (x,y). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Offsets
variable {M : Model} {d e : ℕ}

abbrev Pair (M : Model) := M.EquationSpace × M.EquationSpace

def supply (M : Model) : Kind → Submodule ℝ (Pair M)
  | none => M.stars
  | some S => (M.common S).prod ⊥

structure Family (M : Model) (d : ℕ) where
  gen : Kind → Coords d →ₗ[ℝ] Pair M
  range : ∀ ν, (gen ν).range = supply M ν

theorem family (M : Model) : ∃ d, Nonempty (Family M d) := by
  let d := finrank ℝ (Pair M)
  let f := (coordEquiv (Pair M)).toLinearMap
  choose r hr he using fun ν => lift_on (LinearMap.id : Pair M →ₗ[ℝ] Pair M) (supply M ν)
  refine ⟨d,⟨fun ν => (r ν).comp f,fun ν => ?_⟩⟩
  have hf : f.range = ⊤ := LinearMap.range_eq_top.mpr (coordEquiv _).surjective
  rw [LinearMap.range_comp_of_range_eq_top _ hf]
  refine le_antisymm ?_ (fun v hv => ⟨v,he ν v ⟨v,hv,rfl⟩⟩)
  rintro _ ⟨x,rfl⟩
  exact hr _ _

def combine {P : Type} [AddCommGroup P] [Module ℝ P] (w : ℤ × ℤ) :
    P × P →ₗ[ℝ] P :=
  (w.1 : ℝ) • LinearMap.fst _ _ _ + (w.2 : ℝ) • LinearMap.snd _ _ _

@[simp] theorem combine_apply {P : Type} [AddCommGroup P] [Module ℝ P] (w : ℤ × ℤ) (p : P × P) :
    combine w p = (w.1 : ℝ) • p.1 + (w.2 : ℝ) • p.2 := rfl

namespace Family
variable (F : Family M d) {l : Counts}

def agg (w : Coeff l) (i : Slot l) : Coords d →ₗ[ℝ] M.EquationSpace :=
  (combine (w i)).comp (F.gen i.1)

theorem agg_range (w : Coeff l) (i : Slot l) :
    (F.agg w i).range = (supply M i.1).map (combine (w i)) := by
  rw [agg,LinearMap.range_comp,F.range]

theorem common_le (w : Coeff l) {S : Block} (hs : S ∈ active w) :
    M.common S ≤ ⨆ i, (F.agg w i).range := by
  obtain ⟨j,hj⟩ := mem_active.mp hs
  let i : Slot l := ⟨some S,j⟩
  have hn : ((w i).1 : ℝ) ≠ 0 := by exact_mod_cast hj
  refine le_trans ?_ (le_iSup (fun i => (F.agg w i).range) i)
  rw [F.agg_range]
  intro x hx
  refine ⟨(((w i).1 : ℝ)⁻¹ • x,0),⟨(M.common S).smul_mem _ hx,zero_mem _⟩,?_⟩
  simp [smul_inv_smul₀ hn]

theorem mixed_le (w : Coeff l) :
    M.mixed (spanPairs w) ≤ ⨆ i, (F.agg w i).range := by
  let Y := ⨆ i, (F.agg w i).range
  apply (M.mixed_le_iff _ _).mpr
  intro c hc
  rintro _ ⟨p,rfl⟩
  change M.pencil c p ∈ Y
  induction hc using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨j,rfl⟩ := ha
    apply Submodule.mem_iSup_of_mem (⟨none,j⟩ : Slot l)
    rw [F.agg_range]
    exact ⟨p.val,p.property,by simp [rat,Model.pencil_apply]⟩
  | zero => simp [Model.pencil_apply]
  | add a b _ _ ha hb =>
    have he : M.pencil (a+b) p = M.pencil a p + M.pencil b p := by
      simp [Model.pencil_apply,add_smul,add_add_add_comm]
    rw [he]
    exact add_mem ha hb
  | smul a c _ h =>
    have he : M.pencil (a • c) p = (a : ℝ) • M.pencil c p := by
      simp [Model.pencil_apply,smul_add,mul_smul]
    rw [he]
    exact Y.smul_mem _ h

def projected (π : M.EquationSpace →ₗ[ℝ] Coords e) (w : Coeff l) (i : Slot l) :=
  π.comp (F.agg w i)

theorem rank_le {π : M.EquationSpace →ₗ[ℝ] Coords e} (hπ : π.ker = M.B.range) (w : Coeff l) :
    M.quotientRank (active w) (spanPairs w) ≤ finrank ℝ ↥(⨆ i, (F.projected π w i).range) := by
  rw [M.quotientRank_with hπ]
  apply Submodule.finrank_mono
  have h := Submodule.map_mono (f := π)
    (sup_le (F.mixed_le w) (iSup₂_le (f := fun S (_ : S ∈ active w) => M.common S) fun S hs => F.common_le w hs))
  rw [Submodule.map_iSup] at h
  simpa only [projected,LinearMap.range_comp] using h

end Family
end ThreeSensors.Offsets
