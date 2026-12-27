module

public import Solution.LinearBounds

/-! Uniform separation on independent subfamilies of a fixed finite set of
vectors, with no dependence on the number of repeated columns. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Separation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem separate_one {v : E} {T : Set E} (h : v ∉ Submodule.span ℝ T) :
    ∃ f : E →ₗ[ℝ] ℝ, f v = 1 ∧ ∀ t ∈ T, f t = 0 := by
  let Q := (Submodule.span ℝ T).mkQ
  have hv : Q v ≠ 0 := fun hz => h ((Submodule.Quotient.mk_eq_zero _).mp hz)
  let l := LinearMap.toSpanSingleton ℝ _ (Q v)
  obtain ⟨g,hg⟩ := l.exists_leftInverse_of_injective (LinearMap.ker_toSpanSingleton _ hv)
  refine ⟨g.comp Q,?_,fun t ht => ?_⟩
  · have he : g ((1:ℝ) • Q v) = 1 := DFunLike.congr_fun hg 1
    simpa using he
  · have hz : Q t = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.subset_span ht)
    rw [LinearMap.comp_apply,hz,map_zero]

structure DualBound (D : Set E) (K : ℝ) : Prop where
  pos : 0 < K
  separate : ∀ v ∈ D, ∀ T ⊆ D, v ∉ Submodule.span ℝ T →
    ∃ f : E →ₗ[ℝ] ℝ, f v = 1 ∧ (∀ t ∈ T, f t = 0) ∧ ∀ x, ‖f x‖ ≤ K * ‖x‖

theorem dual_bound {D : Set E} (hD : D.Finite) : ∃ K, DualBound D K := by
  let S := {p : E × Set E | p.1 ∈ D ∧ p.2 ⊆ D ∧ p.1 ∉ Submodule.span ℝ p.2}
  have hS : S.Finite := (hD.prod hD.powerset).subset fun _ h => ⟨h.1,h.2.1⟩
  let := hS.fintype
  choose f hf hg using fun p : S => separate_one p.property.2.2
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun p : S => ‖(f p).toContinuousLinearMap‖)
  refine ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun v hv T ht he => ?_⟩
  let p : S := ⟨(v,T),hv,ht,he⟩
  exact ⟨f p,hf p,hg p,fun x => ((f p).toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hB (Set.mem_range_self p)).trans (le_max_right _ _))
      (norm_nonneg x))⟩

variable {D : Set E} {K R : ℝ} {I J : Type} [Fintype I] [Fintype J] {N : ℕ}

def value (H : ℝ) (v : I → E) (x : I → Fin N) := ∑ i, (H * (x i).val) • v i

omit [FiniteDimensional ℝ E] in
theorem DualBound.unique (hK : DualBound D K) {H : ℝ} (hH : 2 * K * R < H)
    (hR : 0 ≤ R) {v : I → E} (hv : ∀ i, v i ∈ D) {e : J → I}
    (hl : LinearIndependent ℝ (v ∘ e))
    {x y : I → Fin N} (hx : ‖value H v x‖ ≤ R) (hy : ‖value H v y‖ ≤ R)
    (he : ∀ i ∉ Set.range e, x i = y i) : x = y := by
  funext i
  by_cases hb : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hb
    obtain ⟨f,hf,hf',hf''⟩ := hK.separate _ (hv (e j)) _ (Set.image_subset_iff.mpr
      (fun k _ => hv (e k))) (hl.notMem_span j)
    have hu := (hf'' _).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_le hx hy) hK.pos.le)
    have hsum : f (value H v x - value H v y) =
        H * ((x (e j)).val : ℝ) - H * ((y (e j)).val : ℝ) := by
      unfold value
      rw [← Finset.sum_sub_distrib,map_sum,Finset.sum_eq_single (e j)]
      · simp [hf]
      · intro i _ hne
        by_cases hb : i ∈ Set.range e
        · obtain ⟨k,rfl⟩ := hb
          have hz : f (v (e k)) = 0 := hf' _ (Set.mem_image_of_mem _
            (show k ∈ ({j} : Set J)ᶜ from fun h => hne (congrArg e h)))
          simp [hz]
        · rw [he i hb,sub_self,map_zero]
      · simp
    by_contra hne
    have hn : (1:ℝ) ≤ |((x (e j)).val : ℝ) - (y (e j)).val| := by
      rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with h|h
      · have h' : ((x (e j)).val : ℝ) + 1 ≤ (y (e j)).val := by exact_mod_cast h
        exact le_abs.mpr (Or.inr (by linarith))
      · have h' : ((y (e j)).val : ℝ) + 1 ≤ (x (e j)).val := by exact_mod_cast h
        exact le_abs.mpr (Or.inl (by linarith))
    have hp := hK.pos
    have hp' : 0 ≤ H := (by positivity : 0 ≤ 2 * K * R).trans hH.le
    rw [hsum,← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp'] at hu
    linarith [mul_le_mul_of_nonneg_left hn hp']
  · exact he i hb

end ThreeSensors.Separation
