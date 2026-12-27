module

public import Solution.Factor

/-! Linear sections through two compatible linear relations. Their
intersection can carry a further prescribed section on a smaller domain. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Relation
variable {E V : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]

def domain (C : Submodule ℝ (E × V)) := C.map (LinearMap.fst ℝ E V)

def Fits (g : E →ₗ[ℝ] V) (C : Submodule ℝ (E × V)) : Prop :=
  ∀ x ∈ domain C, (x,g x) ∈ C

theorem mem_domain {C : Submodule ℝ (E × V)} {x : E} :
    x ∈ domain C ↔ ∃ y, (x,y) ∈ C := by
  constructor
  · rintro ⟨⟨u,v⟩,h,e⟩
    exact ⟨v,(show u = x from e) ▸ h⟩
  · rintro ⟨y,h⟩
    exact ⟨_,h,rfl⟩

theorem domain_mono {A B : Submodule ℝ (E × V)} (h : A ≤ B) :
    domain A ≤ domain B := Submodule.map_mono h

theorem select (C : Submodule ℝ (E × V)) : ∃ g, Fits g C := by
  obtain ⟨u,hu,h⟩ := lift_on (LinearMap.fst ℝ E V) C
  refine ⟨(LinearMap.snd ℝ E V).comp u,fun x hx => ?_⟩
  have he : (x,((LinearMap.snd ℝ E V).comp u) x) = u x :=
    Prod.ext (h _ hx).symm rfl
  rw [he]
  exact hu x

theorem extend {D : Submodule ℝ E} {C : Submodule ℝ (E × V)}
    {g : E →ₗ[ℝ] V} (h : ∀ x ∈ D, (x,g x) ∈ C) :
    ∃ l, Fits l C ∧ ∀ x ∈ D, l x = g x := by
  obtain ⟨r,hr,h'⟩ := lift_on (LinearMap.id (R := ℝ) (M := E)) D
  rw [Submodule.map_id] at h'
  obtain ⟨f,hf⟩ := select C
  refine ⟨g.comp r + f.comp (LinearMap.id-r),?_,?_⟩
  · intro x hx
    have hh := h (r x) (hr x)
    have hu : r x ∈ domain C := mem_domain.mpr ⟨_,hh⟩
    have hv := C.add_mem hh (hf _ ((domain C).sub_mem hx hu))
    change (r x + (x-r x),g (r x) + f (x-r x)) ∈ C at hv
    rw [add_sub_cancel] at hv
    exact hv
  · intro x hx
    have he : r x = x := h' x hx
    simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
      he,sub_self,map_zero,add_zero]

theorem glue {D F : Submodule ℝ E} {g f : E →ₗ[ℝ] V}
    (h : ∀ x ∈ D ⊓ F, g x = f x) :
    ∃ l : E →ₗ[ℝ] V, (∀ x ∈ D, l x = g x) ∧ ∀ x ∈ F, l x = f x := by
  obtain ⟨p,_,hp⟩ := factor_on (f := D.mkQ) (g := f-g) (P := F) (U := ⊤)
    (fun x hx he => sub_eq_zero.mpr (h x ⟨(Submodule.Quotient.mk_eq_zero _).mp he,hx⟩).symm)
    (fun _ _ => trivial)
  refine ⟨g + p.comp D.mkQ,?_,?_⟩
  · intro x hx
    simp only [LinearMap.add_apply,LinearMap.comp_apply,
      show D.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero,add_zero]
  · intro x hx
    rw [LinearMap.add_apply,LinearMap.comp_apply,hp x hx,LinearMap.sub_apply,add_sub_cancel]

theorem four {C A B T : Submodule ℝ (E × V)}
    (h₀ : C ≤ A ⊓ B) (h₁ : A ⊔ B ≤ T)
    (h₂ : domain A ⊓ domain B ≤ domain (A ⊓ B)) :
    ∃ f, Fits f C ∧ Fits f A ∧ Fits f B ∧ Fits f T := by
  obtain ⟨c,hc⟩ := select C
  obtain ⟨g,hg,hg'⟩ := extend (D := domain C) (g := c) (C := A ⊓ B)
    (fun x hx => h₀ (hc x hx))
  obtain ⟨l,hl,hl'⟩ := extend (D := domain (A ⊓ B)) (g := g) (C := A)
    (fun x hx => (hg x hx).1)
  obtain ⟨r,hr,hr'⟩ := extend (D := domain (A ⊓ B)) (g := g) (C := B)
    (fun x hx => (hg x hx).2)
  obtain ⟨p,hp,hp'⟩ := glue (D := domain A) (F := domain B) (g := l) (f := r)
    (fun x hx => (hl' _ (h₂ hx)).trans (hr' _ (h₂ hx)).symm)
  have ha (x) (hx : x ∈ domain A) : (x,p x) ∈ A := by rw [hp x hx]; exact hl _ hx
  have hb (x) (hx : x ∈ domain B) : (x,p x) ∈ B := by rw [hp' x hx]; exact hr _ hx
  have ht (x) (hx : x ∈ domain A ⊔ domain B) : (x,p x) ∈ T := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add]
    exact h₁ (Submodule.mem_sup.mpr ⟨_,ha u hu,_,hb v hv,rfl⟩)
  obtain ⟨f,hf,he⟩ := extend ht
  refine ⟨f,?_,?_,?_,hf⟩
  · intro x hx
    have hm := domain_mono h₀ hx
    have hA := domain_mono (show A ⊓ B ≤ A from inf_le_left) hm
    rw [he x (Submodule.mem_sup_left hA),hp x hA,hl' x hm,hg' x hx]
    exact hc x hx
  · intro x hx
    rw [he x (Submodule.mem_sup_left hx)]
    exact ha x hx
  · intro x hx
    rw [he x (Submodule.mem_sup_right hx)]
    exact hb x hx

end ThreeSensors.Relation
