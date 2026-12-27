module

public import Solution.RankSpace

/-! Proposition 5.1, valuation argument. The hypothesis for a nonvertical
line refers to the joint constrained triple. The projection loss and the
deficits appear together as lower bounds for joins with the target image. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors
variable {M : Model} {L : Type*} [Lattice L] [OrderBot L]

structure Geometry (M : Model) (L : Type*) [Lattice L] [OrderBot L] extends Dimension L where
  grid : M.Space → L
  dim : ∀ U, h (grid U) = (finrank ℝ U : ℝ)
  join : ∀ U W, grid (U ⊔ W) = grid U ⊔ grid W
  meet : ∀ U W, grid (U ⊓ W) = grid U ⊓ grid W

namespace Geometry
open Dimension Model

variable (G : Geometry M L) (V : Sensor → L)

theorem mono_grid : Monotone G.grid := by
  intro S T h
  exact sup_eq_right.mp (by rw [← G.join,sup_eq_right.mpr h])

def Lines : Prop := ∀ t : ℚ, ∃ Z : L, Z ≤ core (V 0) (V 1) (V 2) ∧
  Z ≤ G.grid (M.mixed (slope t)) ∧ part (V 0) (V 1) (V 2) ≤ Z ⊔ V 1

theorem directions (hV : ∀ i, V i ≤ G.grid (M.U i)) (hL : G.Lines V)
    (J : Finset Block) (E : Plane) :
    Directions (V 0) (V 1) (V 2) (G.grid (M.testSpace J E)) E := by
  have h (E : Plane) : G.grid (M.mixed E) ≤ G.grid (M.testSpace J E) :=
    G.mono_grid (le_sup_of_le_right le_sup_left)
  have hp (i j : Sensor) : part (V i) (V j) (V 2) ≤ G.grid (part (M.U i) (M.U j) (M.U 2)) := by
    rw [part,part,G.meet,G.join]
    exact inf_le_inf (hV i) (sup_le_sup (hV j) (hV 2))
  constructor
  · rintro t rfl
    obtain ⟨Z,hZ,hg,he⟩ := hL t
    exact ⟨Z,hZ,hg.trans (h _),he⟩
  · rintro rfl
    exact (hp 1 0).trans ((G.mono_grid (M.part_mixed_right
      (Submodule.subset_span (Set.mem_singleton _)))).trans (h _))
  · rintro rfl
    exact ⟨(hp 0 1).trans ((G.mono_grid (M.part_mixed_left (Submodule.mem_top))).trans (h _)),
      (hp 1 0).trans ((G.mono_grid (M.part_mixed_right (Submodule.mem_top))).trans (h _))⟩

theorem ordinary_test (hV : ∀ i, V i ≤ G.grid (M.U i)) (hL : G.Lines V)
    (J : Finset Block) (E : Plane) :
    (finrank ℚ E : ℝ) * G.star (V 0) (V 1) (V 2) + ∑ S ∈ J, G.ordinary (V 0) (V 1) (V 2) S ≤
    G.h (total (V 0) (V 1) (V 2) ⊓ G.grid (M.testSpace J E)) := by
  have h {S : Block} (hs : S ∈ J) : G.grid (M.common S) ≤ G.grid (M.testSpace J E) :=
    G.mono_grid (M.common_test hs)
  have hp (i j : Sensor) (hs : Block.pair i j ∈ J) : V i ⊓ V j ≤ G.grid (M.testSpace J E) := by
    refine le_trans ?_ (h hs)
    rw [M.common_pair,G.meet]
    exact inf_le_inf (hV i) (hV j)
  have hi (i : Sensor) (hs : Block.single i ∈ J) : V i ≤ G.grid (M.testSpace J E) := by
    refine le_trans ?_ (h hs)
    rw [M.common_single]
    exact hV i
  refine G.test (G.directions V hV hL J E) (fun hs => le_trans ?_ (h hs))
    (hp _ _) (hp _ _) (hp _ _) (hi _) (hi _) (hi _)
  rw [M.common_all,G.meet,G.meet]
  exact inf_le_inf (inf_le_inf (hV _) (hV _)) (hV _)

def Gains (δ : Triple) : Prop := ∀ S : Finset Sensor,
  G.h (total (V 0) (V 1) (V 2)) + finrank ℝ M.B.range + ∑ i ∈ S, δ i ≤
    G.h (total (V 0) (V 1) (V 2) ⊔ G.grid (M.B.range ⊔ M.spaceSum S))

theorem weight_test {δ : Triple} (hV : ∀ i, V i ≤ G.grid (M.U i)) (hL : G.Lines V)
    (hG : G.Gains V δ) (J : Finset Block) (E : Plane) :
    (finrank ℚ E : ℝ) * G.star (V 0) (V 1) (V 2) +
      ∑ S ∈ J, (G.ordinary (V 0) (V 1) (V 2) S + singles δ S) ≤ (M.quotientRank J E : ℝ) := by
  rw [Finset.sum_add_distrib,sum_selected]
  have hg := (hG (selected J)).trans (G.mono (sup_le_sup_left (G.mono_grid
    (M.selected_le (J := J) (E := E))) _))
  have he := G.law (total (V 0) (V 1) (V 2)) (G.grid (M.testSpace J E))
  rw [G.dim,M.test_dim,Nat.cast_add] at he
  linarith [G.ordinary_test V hV hL J E]

theorem program {δ a : Triple} (ha : 0 ≤ a) (hd : 0 ≤ δ)
    (hV : ∀ i, V i ≤ G.grid (M.U i)) (hL : G.Lines V)
    (hD : ∀ i, (finrank ℝ (M.U i) : ℝ) - a i ≤ G.h (V i) + δ i)
    (hG : G.Gains V δ) : a ∈ M.program := by
  let w := G.ordinary (V 0) (V 1) (V 2)
  let s := G.star (V 0) (V 1) (V 2)
  refine mem_program_iff.mpr ⟨ha,w + singles δ,s,⟨add_nonneg (G.ordinary_nonneg _ _ _)
    (singles_nonneg hd),G.star_nonneg _ _ _,G.weight_test V hV hL hG⟩,fun i => ?_⟩
  have hi : incident (w + singles δ) i = incident w i + δ i := by
    simpa using incident_linear w (singles δ) 1 1 i
  rw [hi,← add_assoc,show s + incident w i = G.h (V i) from G.local_count V i]
  exact hD i

end Geometry
end ThreeSensors
