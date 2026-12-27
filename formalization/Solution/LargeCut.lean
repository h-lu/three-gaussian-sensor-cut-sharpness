module

public import Solution.FullExtension

/-! The converse for any minimal point with a nonsingleton tight cut. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors
variable {M : Model} {a : Triple}

theorem large_or_singletons (h : a ∈ M.minimal) :
    (∃ j, M.hidden a j = M.core a) ∨ ∀ j, M.tight a {j} := by
  by_cases hp : ∃ j, M.hidden a j = M.core a
  · exact .inl hp
  right
  intro i
  obtain ⟨S,hi,hs⟩ := (Model.minimal_iff h.1).mp h i
  have he : S = {i} := by
    apply Finset.Subset.antisymm _ (Finset.singleton_subset_iff.mpr hi)
    intro j hj
    by_contra hn
    have hji : j ≠ i := fun e => hn (Finset.mem_singleton.mpr e)
    obtain ⟨o,rfl⟩ := Order3.exists_last i
    rcases o.cases j with rfl|rfl|rfl
    · apply hp
      refine ⟨o.j,M.hidden_of_tight a hs ?_⟩
      intro t ht
      rcases o.cases t with rfl|rfl|rfl
      · exact hj
      · simp at ht
      · exact hi
    · apply hp
      refine ⟨o.i,M.hidden_of_tight a hs ?_⟩
      intro t ht
      rcases o.cases t with rfl|rfl|rfl
      · simp at ht
      · exact hj
      · exact hi
    · exact hji rfl
  rwa [← he]

theorem Model.Valid.large_cut (h : M.Valid) (ha : a ∈ M.sequential M.MSE ∩ M.minimal)
    (hl : ∃ j, M.hidden a j = M.core a) : a ∈ M.program := by
  obtain ⟨P⟩ := Asymp.Setting.of_mem h ha
  exact P.program_two_kernels hl

end ThreeSensors
