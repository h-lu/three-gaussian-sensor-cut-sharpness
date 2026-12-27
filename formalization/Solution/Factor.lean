module

public import Solution.Graph

/-! Linear lifting and factorization with both domain and image restrictions. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors

variable {K E F H : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] [AddCommGroup H] [Module K H]

theorem relative_complement {P Q : Submodule K E} (h : P ≤ Q) :
    ∃ T : Submodule K E, Disjoint P T ∧ P ⊔ T = Q := by
  obtain ⟨R,hR⟩ := P.exists_isCompl
  exact ⟨R ⊓ Q,hR.disjoint.mono_right inf_le_left,
    by rw [← sup_inf_assoc_of_le _ h,hR.sup_eq_top,top_inf_eq]⟩

theorem lift_range {f : E →ₗ[K] F} {g : H →ₗ[K] F} (h : g.range ≤ f.range) :
    ∃ d : H →ₗ[K] E, ∀ x, f (d x) = g x := by
  obtain ⟨r,hr⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let p := g.codRestrict f.range (fun x => h (LinearMap.mem_range_self g x))
  exact ⟨r.comp p,fun x => congrArg Subtype.val (DFunLike.congr_fun hr (p x))⟩

theorem lift_on (f : E →ₗ[K] F) (P : Submodule K E) :
    ∃ r : F →ₗ[K] E, (∀ v, r v ∈ P) ∧ ∀ v ∈ P.map f, f (r v) = v := by
  let Q := P.map f
  have hl : Q.subtype.range ≤ (f.domRestrict P).range := by
    rw [Submodule.range_subtype,LinearMap.range_domRestrict]
  obtain ⟨r,hr⟩ := lift_range hl
  obtain ⟨g,hg⟩ := r.exists_extend
  refine ⟨P.subtype.comp g,fun v => (g v).property,fun v hv => ?_⟩
  let w : Q := ⟨v,hv⟩
  have he : g v = r w := DFunLike.congr_fun hg w
  rw [LinearMap.comp_apply,he]
  exact hr w

theorem factor_on {f : E →ₗ[K] F} {g : E →ₗ[K] H} {P : Submodule K E} {U : Submodule K H}
    (hk : ∀ x ∈ P, f x = 0 → g x = 0) (hr : ∀ x ∈ P, g x ∈ U) :
    ∃ l : F →ₗ[K] H, (∀ v, l v ∈ U) ∧ ∀ x ∈ P, l (f x) = g x := by
  obtain ⟨r,hr',he⟩ := lift_on f P
  refine ⟨g.comp r,fun v => hr _ (hr' v),fun x hx => ?_⟩
  have hz := hk (r (f x) - x) (P.sub_mem (hr' _) hx)
    (by rw [map_sub,he _ ⟨x,hx,rfl⟩,sub_self])
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

theorem split_subspaces (U V : Submodule K E) :
    ∃ l r : E →ₗ[K] E, (∀ x, l x ∈ U) ∧ (∀ x, r x ∈ V) ∧
      ∀ x ∈ U ⊔ V, l x + r x = x := by
  let f := U.subtype.coprod V.subtype
  obtain ⟨g,_,he⟩ := lift_on f ⊤
  rw [Submodule.map_top,← Submodule.sup_eq_range] at he
  exact ⟨U.subtype.comp ((LinearMap.fst _ _ _).comp g),
    V.subtype.comp ((LinearMap.snd _ _ _).comp g),fun x => (g x).1.property,
    fun x => (g x).2.property,he⟩

end ThreeSensors
