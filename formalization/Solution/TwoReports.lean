module

public import Solution.Factor
public import Solution.LinearReports

/-! Linear recovery from two local reports on a restricted support. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors

/-- If U and V cover the demand and contain the two private target spaces,
a sum of local maps into U and V recovers the demand. -/
theorem two_reports {E I J H : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup I] [Module ℝ I]
    [AddCommGroup J] [Module ℝ J] [AddCommGroup H] [Module ℝ H]
    (f : E →ₗ[ℝ] I) (g : E →ₗ[ℝ] J) (F : E →ₗ[ℝ] H)
    {A : Submodule ℝ E} {U V : Submodule ℝ H}
    (hk : ∀ x ∈ A, f x = 0 → g x = 0 → F x = 0)
    (hu : (A ⊓ g.ker).map F ≤ U) (hv : (A ⊓ f.ker).map F ≤ V) (ht : A.map F ≤ U ⊔ V) :
    ∃ (p : I →ₗ[ℝ] H) (q : J →ₗ[ℝ] H), p.range ≤ U ∧ q.range ≤ V ∧
      ∀ x ∈ A, p (f x) + q (g x) = F x := by
  obtain ⟨u,hU,hu'⟩ := factor_on (P := A ⊓ g.ker) (g := F) (f := f)
    (fun x hx h => hk x hx.1 h hx.2) (fun x hx => hu ⟨x,hx,rfl⟩)
  obtain ⟨v,hV,hv'⟩ := factor_on (P := A ⊓ f.ker) (g := F) (f := g)
    (fun x hx h => hk x hx.1 hx.2 h) (fun x hx => hv ⟨x,hx,rfl⟩)
  let R := F - u.comp f - v.comp g
  have hR (x) (hx : x ∈ A) : R x ∈ U ⊔ V :=
    sub_mem (sub_mem (ht ⟨x,hx,rfl⟩) (Submodule.mem_sup_left (hU _))) (Submodule.mem_sup_right (hV _))
  have h₁ (x) (hx : x ∈ A) (hf : f x = 0) : R x = 0 := by
    simp [R,hf,hv' x ⟨hx,hf⟩]
  have h₂ (x) (hx : x ∈ A) (hg : g x = 0) : R x = 0 := by
    simp [R,hg,hu' x ⟨hx,hg⟩]
  obtain ⟨l,r,hl,hr,he⟩ := split_subspaces U V
  obtain ⟨l',hl',hel⟩ := factor_on (g := l.comp R) (P := A) (f := f)
    (fun x hx hf => by rw [LinearMap.comp_apply,h₁ x hx hf,map_zero]) (fun _ _ => hl _)
  obtain ⟨r',hr',her⟩ := factor_on (g := r.comp R) (P := A) (f := g)
    (fun x hx hg => by rw [LinearMap.comp_apply,h₂ x hx hg,map_zero]) (fun _ _ => hr _)
  refine ⟨u + l', v + r',?_,?_,fun x hx => ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact add_mem (hU x) (hl' x)
  · rintro _ ⟨x,rfl⟩
    exact add_mem (hV x) (hr' x)
  · rw [LinearMap.add_apply,LinearMap.add_apply,hel x hx,her x hx,LinearMap.comp_apply,
      LinearMap.comp_apply,add_add_add_comm,he _ (hR x hx)]
    simp only [R,LinearMap.sub_apply,LinearMap.comp_apply]
    abel

structure Order3 where
  i : Sensor
  j : Sensor
  k : Sensor
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

namespace Order3
variable (o : Order3)

theorem cases (t : Sensor) : t = o.i ∨ t = o.j ∨ t = o.k := by
  obtain ⟨i,j,k,hi,hj,hk⟩ := o
  revert t
  change ∀ t, t = i ∨ t = j ∨ t = k
  revert i j k
  decide

def swap : Order3 := ⟨o.j,o.i,o.k,o.ij.symm,o.jk,o.ik⟩

theorem exists_last (k : Sensor) : ∃ o : Order3, o.k = k := by
  have h : ∀ k : Sensor, ∃ i j : Sensor, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨i,j,h₁,h₂,h₃⟩ := h k
  exact ⟨⟨i,j,k,h₁,h₂,h₃⟩,rfl⟩

def assemble {D : Sensor → Type*} (x : D o.i) (y : D o.j) (z : D o.k) (t : Sensor) : D t :=
  if h : o.i = t then h ▸ x else if h : o.j = t then h ▸ y else
    (show o.k = t from (o.cases t |>.resolve_left (Ne.symm ‹o.i ≠ t›) |>.resolve_left
      (Ne.symm ‹o.j ≠ t›)).symm) ▸ z

variable {D : Sensor → Type*} (x : D o.i) (y : D o.j) (z : D o.k)
@[simp] theorem assemble_i : o.assemble x y z o.i = x := by simp [assemble]
@[simp] theorem assemble_j : o.assemble x y z o.j = y := by simp [assemble,o.ij]
@[simp] theorem assemble_k : o.assemble x y z o.k = z := by simp [assemble,o.ik,o.jk]

def budget (x y z : ℝ) : Triple := o.assemble (D := fun _ => ℝ) x y z

@[simp] theorem budget_i (x y z : ℝ) : o.budget x y z o.i = x := o.assemble_i _ _ _
@[simp] theorem budget_j (x y z : ℝ) : o.budget x y z o.j = y := o.assemble_j _ _ _
@[simp] theorem budget_k (x y z : ℝ) : o.budget x y z o.k = z := o.assemble_k _ _ _

end Order3
end ThreeSensors
