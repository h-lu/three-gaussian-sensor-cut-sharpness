module

public import Solution.Pivots

/-! A failure of injectivity forces a proper nonzero tight subspace. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Blowup
variable {E F G : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
  [AddCommGroup F] [Module ℚ F] [FiniteDimensional ℚ F] [AddCommGroup G] [Module ℚ G]
  (L : G →ₗ[ℚ] E →ₗ[ℚ] F) {k : ℕ}

theorem tight_space (h : Hall L) (hk : finrank ℚ E * finrank ℚ E < k)
    (hn : ¬ ∃ a : Fin k → Fin k → G, Function.Injective (array L a)) :
    ∃ V : Submodule ℚ E, 0 < finrank ℚ V ∧ finrank ℚ V < finrank ℚ E ∧
      finrank ℚ V = finrank ℚ (images L V) := by
  obtain ⟨a,x,ha,hx,ht,hpos⟩ := exists_largest L hn
  let V := cols x
  let W := images L V
  let A := array L a
  let Y := power W k
  have hY : Y ≤ A.range := Maximal.contains L ha hx
  have hl : finrank ℚ V ≤ finrank ℚ W := h V
  refine ⟨V,hpos,?_,le_antisymm hl ?_⟩
  · have hker : 0 < finrank ℚ A.ker := by
      by_contra! hn'
      exact hn ⟨a,LinearMap.ker_eq_bot.mp
        (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hn'))⟩
    have hs := Submodule.finrank_mono hY
    have hr := A.finrank_range_add_finrank_ker
    rw [finrank_pi_fintype] at hr
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at hr
    rw [show finrank ℚ Y = _ from dim_power W k] at hs
    exact lt_of_not_ge fun hg => by
      have hu := Nat.mul_le_mul_left k (hg.trans hl)
      omega
  · obtain ⟨ι,j,hj,hs,hli⟩ := exists_linearIndependent' ℚ x
    let := Fintype.ofInjective j hj
    let p : (Fin k → E) →ₗ[ℚ] (ι → E) := select j
    let P := Y.comap A
    have hP : finrank ℚ Y ≤ finrank ℚ P := by
      have he : P.map A = Y := (Submodule.map_comap_eq _ _).trans (inf_eq_right.mpr hY)
      exact he ▸ Submodule.finrank_map_le A P
    have hker : P ⊓ p.ker ≤ power V k := pivot_bound L hs ha hx ht
    have hp : finrank ℚ (P.map p) ≤ finrank ℚ E * finrank ℚ E := by
      apply (Submodule.finrank_le _).trans
      rw [finrank_pi_fintype]
      simpa using Nat.mul_le_mul_right (finrank ℚ E) hli.fintype_card_le_finrank
    have hu := Submodule.finrank_mono hker
    rw [dim_power] at hu
    rw [show finrank ℚ Y = _ from dim_power W k] at hP
    have hr := rank_on p P
    change finrank ℚ W ≤ finrank ℚ V
    by_contra! hg
    have he := Nat.mul_le_mul_left k hg
    rw [Nat.mul_succ] at he
    omega

end ThreeSensors.Blowup
