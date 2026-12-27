module

public import Solution.LargeCut
public import Solution.PrivateMatch
public import Solution.Operational

/-! Necessity at every minimal point, the vertex criterion and the
price test, including all nonnegative prices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology ENNReal
namespace ThreeSensors.Model
variable {M : Model} {p a : Triple}

theorem Valid.minimal_program (h : M.Valid)
    (ha : a ∈ M.sequential M.MSE ∩ M.minimal) : a ∈ M.program := by
  rcases large_or_singletons ha.2 with hl | hs
  · exact h.large_cut ha hl
  obtain ⟨P⟩ := Asymp.Setting.of_mem h ha
  exact P.private_converse hs

theorem Valid.minimal_eq (h : M.Valid) :
    M.sequential M.MSE ∩ M.minimal = M.program ∩ M.minimal :=
  Set.Subset.antisymm (fun _ ha => ⟨h.minimal_program ha,ha.2⟩)
    (fun _ ha => ⟨M.full_subset_sequential _ (h.program_mse ha.1),ha.2⟩)

theorem Valid.vertex_iff (h : M.Valid) :
    M.full M.MSE = M.cuts ↔ M.cuts.extremePoints ℝ ⊆ M.program := by
  refine ⟨fun he a ha => ?_,h.cuts_of_vertices⟩
  exact h.minimal_program ⟨M.full_subset_sequential _ (he.symm ▸ ha.1),M.vertex_minimal ha⟩

theorem Valid.price_iff (h : M.Valid) (hp : 0 ≤ p) :
    M.lowerCost p = ENNReal.ofReal (M.cutMinimum p) ↔ (M.face p ∩ M.program).Nonempty := by
  by_cases hz : ∃ i, p i = 0
  · exact h.free_price hp hz
  refine ⟨fun he => ?_,h.face_eq hp⟩
  have ht : ∀ i, 0 < p i := fun i => (hp i).lt_of_ne (fun e => hz ⟨i,e.symm⟩)
  obtain ⟨a,ha,hm⟩ := h.positive_face ht he
  exact ⟨a,ha,h.minimal_program hm⟩

theorem Valid.price_gap (h : M.Valid) (hp : 0 ≤ p) (hn : ¬(M.face p ∩ M.program).Nonempty) :
    ENNReal.ofReal (M.cutMinimum p) < M.lowerCost p :=
  (h.cutMinimum_le_lowerCost hp).lt_of_ne (fun e => hn ((h.price_iff hp).mp e.symm))

end ThreeSensors.Model
