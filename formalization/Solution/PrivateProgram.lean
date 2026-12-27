module

public import Solution.PrivateReports
public import Solution.Cuts

/-! The compatible residual relations give linear reports whose ranks
are bounded by the singleton cut ranks. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model
variable {M : Model} {a : Triple}

theorem Directional.reports (h : M.Directional) (hp : M.Match) (hv : M.Valid) :
    ∃ g : (i : Sensor) → Vec (M.m i) →ₗ[ℝ] Vec M.s, (∀ i, (g i).range ≤ M.privateImage i) ∧
      ∀ x : M.X, ∑ i, g i (M.reading i x) = M.F x := by
  obtain ⟨g,hg,h₀,h₁,h₂,ht⟩ := h.third_report hp hv
  let F := M.F - g.comp (M.reading 2)
  obtain ⟨p,q,hu,hv',he⟩ := two_reports (M.reading 0) (M.reading 1) F
    (A := ⊤) (U := M.privateImage 0) (V := M.privateImage 1)
    (fun x _ => h₀ x) (by rintro _ ⟨x,hx,rfl⟩; exact h₂ x hx.2)
    (by rintro _ ⟨x,hx,rfl⟩; exact h₁ x hx.2) (by rintro _ ⟨x,_,rfl⟩; exact ht x)
  let o : Order3 := ⟨0,1,2,by decide,by decide,by decide⟩
  let r := o.assemble (D := fun i => Vec (M.m i) →ₗ[ℝ] Vec M.s) p q g
  have e₀ : r 0 = p := o.assemble_i (D := fun i => Vec (M.m i) →ₗ[ℝ] Vec M.s) p q g
  have e₁ : r 1 = q := o.assemble_j (D := fun i => Vec (M.m i) →ₗ[ℝ] Vec M.s) p q g
  have e₂ : r 2 = g := o.assemble_k (D := fun i => Vec (M.m i) →ₗ[ℝ] Vec M.s) p q g
  refine ⟨r,?_,fun x => ?_⟩
  · intro i
    rcases o.cases i with rfl|rfl|rfl
    · change (r 0).range ≤ M.privateImage 0
      rwa [e₀]
    · change (r 1).range ≤ M.privateImage 1
      rwa [e₁]
    · change (r 2).range ≤ M.privateImage 2
      rwa [e₂]
  · rw [Fin.sum_univ_three,e₀,e₁,e₂,he x Submodule.mem_top]
    exact sub_add_cancel _ _

theorem private_program (hv : M.Valid) (h : M.Directional) (hp : M.Match)
    (ha : a ∈ M.cuts) : a ∈ M.program := by
  obtain ⟨g,hg,he⟩ := h.reports hp hv
  apply program_of_reports (E := fun _ => Vec M.s) (cuts_nonneg ha) g
  · intro j
    have ht := ha {j}
    rw [Finset.sum_singleton] at ht
    exact (Nat.cast_le.mpr (Submodule.finrank_mono (hg j))).trans ht
  intro x hx
  rw [← he]
  exact Finset.sum_eq_zero fun j _ => hx j

end ThreeSensors.Model
