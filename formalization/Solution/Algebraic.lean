module

public import Solution.Implement

/-! The bounded overhead conclusion of Theorem 2.4. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Model
open FieldCode

theorem Valid.algebraic_overhead {M : Model} (h : M.Valid) (hg : M.AlgebraicGraph) :
    ∀ a ∈ M.program, M.BoundedOverhead a := by
  obtain ⟨K,hK,hdef⟩ := exists_field hg
  have hsub : M.program ⊆ M.refinable := by
    apply convex_of_rational (convex_refinable M)
    intro a z s ha hw hd hz hs
    obtain ⟨m,hm,⟨e⟩⟩ := hdef.of_rational hw hd hz hs
    exact e.refinable hdef hm ha
  exact fun _ ha => h.overhead_of_refinable (hsub ha)

end ThreeSensors.Model
