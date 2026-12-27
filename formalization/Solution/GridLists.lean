module

public import Solution.GridCount
public import Solution.Fano

/-! Resolving a controlled image from an approximation. Adding an independent
full mesh to any small cluster gives disjoint translates, and the joint
support still has the same dimension bound. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter Real
namespace ThreeSensors.Asymp.Scale
open FD
variable {s : Scale} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {I : Stage → Type} {X : ∀ i, I i → E}

theorem Controlled.local_count (hx : s.Controlled X) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in along, ∀ T : Finset (I i), Set.InjOn (X i) T →
      (∀ a ∈ T, ∀ b ∈ T, K * ‖X i a - X i b‖ ≤ width i / (2:ℝ)^s.b i) →
      (T.card:ℝ) ≤ exp (s.slack (finrank ℝ E) i) := by
  let d := finrank ℝ E
  obtain ⟨K,hK,h⟩ := lower_linear (coordEquiv E).toLinearMap (coordEquiv E).injective
  refine ⟨K,hK,?_⟩
  let y := s.spacePoint E
  have hc := (hx.prod (s.controlled_space E)).map
    (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E)
  filter_upwards [hc.count] with i hi T ht hd
  let f (p : I i × s.Cube d i) := X i p.1 + y i p.2
  have hf : Set.InjOn f (T ×ˢ (Finset.univ : Finset (s.Cube d i)) : Finset _) := by
    intro a ha b hb he
    have ha' := (Finset.mem_product.mp ha).1
    have hb' := (Finset.mem_product.mp hb).1
    have hg : a.2 = b.2 := by
      by_contra hne
      have e := (s.point_spacing d i hne).trans_le (h _)
      have he' : y i a.2 - y i b.2 = X i b.1 - X i a.1 := by
        rw [sub_eq_sub_iff_add_eq_add,add_comm (y i a.2)]
        exact he
      rw [map_sub] at e
      change _ < K * ‖y i a.2 - y i b.2‖ at e
      rw [he'] at e
      exact e.not_ge (hd _ hb' _ ha')
    unfold f at he
    rw [hg] at he
    exact Prod.ext (ht ha' hb' (add_right_cancel he)) hg
  have hu := hi _ hf
  rw [Finset.card_product,Finset.card_univ,Nat.cast_mul] at hu
  rw [slack,exp_sub,exp_log (by positivity),le_div_iff₀ (by positivity)]
  exact hu

theorem Controlled.approx [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (hx : s.Controlled X) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in along, ∀ (L : Setoid (I i)) (p : I i → ℝ),
      (∀ a, 0 ≤ p a) → (∀ a b, L a b → p a < 1 → p b < 1 →
        K * ‖X i a - X i b‖ ≤ width i / (2:ℝ)^s.b i) →
      h (Setoid.ker (X i)) L ≤ s.slack (finrank ℝ E) i + log 2 +
        avg p * log (Fintype.card (I i)) := by
  obtain ⟨K,hK,h⟩ := hx.local_count
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with i hi L p hp ht
  apply h_fano_list _ _ (s.slack_nonneg _ _) hp
  intro a T hs hd hg
  apply hi T (fun j hj k hk => hd j hj k hk)
  exact fun j hj k hk => ht j k (L.trans' (L.symm' ((mem_cell _).mp (hs hj)))
    ((mem_cell _).mp (hs hk))) (hg j hj) (hg k hk)

end ThreeSensors.Asymp.Scale
