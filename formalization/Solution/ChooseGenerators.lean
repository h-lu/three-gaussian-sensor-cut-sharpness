module

public import Solution.Generators

/-! Simultaneous separation with a common bound on the chosen parameters. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
namespace ThreeSensors.Offsets.Family

variable {M : Model} {d e : ℕ} (F : Family M d) {π : M.EquationSpace →ₗ[ℝ] Coords e}
  {z : Block → ℝ} {s R : ℝ} {l : Counts}

def Separated (π : M.EquationSpace →ₗ[ℝ] Coords e) (k : ℕ) (R : ℝ)
    (g : Slot l → Coords d) : Prop :=
  ∀ w ∈ tests l k, R < ‖π (∑ i, F.agg w i (g i))‖

theorem choose (hπ : π.ker = M.B.range) (hz : M.Admissible z s) (k : ℕ) (hR : 0 ≤ R) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ b : ℕ in atTop, ∃ g : Slot (counts z s b) → Coords d,
      (∀ i, ‖g i‖ ≤ H * sampleSize k b) ∧ F.Separated π k R g := by
  classical
  let T := (Set.univ : Set Kind) ×ˢ (↑(square k) : Set (ℤ × ℤ))
  let f (a : Kind × (ℤ × ℤ)) := π.comp ((combine a.2).comp (F.gen a.1))
  have ht : T.Finite := Set.finite_univ.prod (square k).finite_toSet
  obtain ⟨H,hH,h⟩ := Separation.select_maps (ht.image f) hR
  refine ⟨H,hH,?_⟩
  filter_upwards [small_union hz k] with b hb
  have hn : 0 < sampleSize k b := by unfold sampleSize; positivity
  have hn' : (1 : ℝ) ≤ sampleSize k b := by exact_mod_cast hn
  have hc (w : Coeff (counts z s b)) (hw : w ∈ tests _ k) (i : Slot (counts z s b)) :
      F.projected π w i ∈ f '' T :=
    ⟨(i.1,w i),⟨Set.mem_univ _,alphabet_sub _ _ ((mem_tests.mp hw).2 i)⟩,rfl⟩
  obtain ⟨g,hg,he⟩ := h hn (f := F.projected π) hc
    ((Finset.sum_le_sum (fun w _ => one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ hn' (F.rank_le hπ w)))).trans_lt hb)
  exact ⟨g,hg,fun w hw => by rw [map_sum]; exact he w hw⟩

end ThreeSensors.Offsets.Family
