module

public import Solution.LinearSelection

/-! Relations prescribing the allowable third report modulo each
of the other two private target spaces. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Relation
variable {E W V : Type} [AddCommGroup E] [Module ℝ E]
   [AddCommGroup W] [Module ℝ W] [AddCommGroup V] [Module ℝ V]
   (q : E →ₗ[ℝ] W) (F : E →ₗ[ℝ] V) (B : Submodule ℝ V)

def residual (U : Submodule ℝ E) (D : Submodule ℝ V) : Submodule ℝ (W × V) where
  carrier := {p | p.2 ∈ B ∧ ∃ x ∈ U, q x = p.1 ∧ F x - p.2 ∈ D}
  zero_mem' := ⟨B.zero_mem,0,U.zero_mem,map_zero _,by simp⟩
  add_mem' := by
    rintro p r ⟨hp,x,hx,he,h⟩ ⟨hr,y,hy,hf,h'⟩
    exact ⟨B.add_mem hp hr,x+y,U.add_mem hx hy,by rw [map_add,he,hf]; rfl,
      by rw [map_add,Prod.snd_add,add_sub_add_comm]; exact D.add_mem h h'⟩
  smul_mem' := by
    rintro k p ⟨hp,x,hx,he,h⟩
    exact ⟨B.smul_mem k hp,k • x,U.smul_mem k hx,by rw [map_smul,he]; rfl,
      by rw [map_smul,Prod.smul_snd,← smul_sub]; exact D.smul_mem k h⟩

variable {q F B} {U U' : Submodule ℝ E} {D D' : Submodule ℝ V}

theorem residual_mono (hu : U ≤ U') (hd : D ≤ D') :
    residual q F B U D ≤ residual q F B U' D' := by
  rintro p ⟨hp,x,hx,he,h⟩
  exact ⟨hp,x,hu hx,he,hd h⟩

theorem dom_residual (hu : U.map F ≤ D ⊔ B) :
    domain (residual q F B U D) = U.map q := by
  apply le_antisymm
  · intro x hx
    obtain ⟨b,hb,v,hv,he,_⟩ := mem_domain.mp hx
    exact ⟨v,hv,he⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨d,hd,b,hb,he⟩ := Submodule.mem_sup.mp (hu ⟨x,hx,rfl⟩)
    exact mem_domain.mpr ⟨b,hb,x,hx,rfl,by change F x - b ∈ D; rwa [← he,add_sub_cancel_right]⟩

theorem Fits.residual_bound {g : W →ₗ[ℝ] V} (h : Fits g (residual q F B U D))
    (hu : U.map F ≤ D ⊔ B) (hk : (U ⊓ q.ker).map F ≤ D)
    {x : E} (hx : x ∈ U) : g (q x) ∈ B ∧ F x - g (q x) ∈ D := by
  have hm : q x ∈ domain (residual q F B U D) := by
    rw [dom_residual hu]
    exact ⟨x,hx,rfl⟩
  obtain ⟨hb,y,hy,he,hd⟩ := h (q x) hm
  refine ⟨hb,?_⟩
  have h₁ : F (x-y) ∈ D := hk ⟨_,⟨U.sub_mem hx hy,LinearMap.mem_ker.mpr
    (by rw [map_sub,he]; exact sub_self _)⟩,rfl⟩
  rw [map_sub] at h₁
  exact (sub_add_sub_cancel _ _ _ : F x - F y + (F y - g (q x)) = _ ) ▸ D.add_mem h₁ hd

end ThreeSensors.Relation
