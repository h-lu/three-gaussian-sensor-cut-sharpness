module

public import Solution.TwoEndpoints
public import Solution.LinearBounds

/-! Independent coordinate grids in the two private target spaces and their
common complement. The private targets may overlap. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors

theorem lift_coords {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] {P : Submodule ℝ E}
    {T : Submodule ℝ F} {f : E →ₗ[ℝ] F} (h : T ≤ P.map f) :
    ∃ (u : Coords (finrank ℝ T) →ₗ[ℝ] E) (p : F →ₗ[ℝ] Coords (finrank ℝ T)),
      (∀ x, u x ∈ P) ∧ (∀ x, f (u x) ∈ T) ∧ ∀ x, p (f (u x)) = x := by
  let e := coordEquiv T
  obtain ⟨r,hr,he⟩ := lift_on f P
  obtain ⟨p,hp⟩ := e.symm.toLinearMap.exists_extend
  let u := r.comp (T.subtype.comp e.toLinearMap)
  have hu x : f (u x) = (e x).val := he _ (h (e x).property)
  refine ⟨u,p,fun x => hr _,fun x => (hu x).symm ▸ (e x).property,fun x => ?_⟩
  rw [hu]
  exact (DFunLike.congr_fun hp (e x)).trans (e.symm_apply_apply x)

theorem subspace_projection {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U T : Submodule ℝ E} (h : Disjoint U T) :
    ∃ r : E →ₗ[ℝ] E, (∀ x ∈ U, r x = 0) ∧ ∀ x ∈ T, r x = x := by
  obtain ⟨l,r,hl,hr,he⟩ := split_subspaces U T
  refine ⟨r,fun x hx => ?_,fun x hx => ?_⟩
  · apply Submodule.disjoint_def.mp h _ _ (hr _)
    rw [show r x = x - l x by rw [eq_sub_iff_add_eq,add_comm]; exact he x (Submodule.mem_sup_left hx)]
    exact U.sub_mem hx (hl x)
  · have he' := he x (Submodule.mem_sup_right hx)
    have hl' : l x ∈ T := by
      rw [eq_sub_of_add_eq he']
      exact T.sub_mem hx (hr x)
    rwa [Submodule.disjoint_def.mp h _ (hl x) hl',zero_add] at he'

namespace Model

structure TwoChart (M : Model) (o : Order3) (free : Bool) (g l d : ℕ) where
  u : Coords g →ₗ[ℝ] M.X
  v : Coords l →ₗ[ℝ] M.X
  t : Coords d →ₗ[ℝ] M.X
  p : Vec M.s →ₗ[ℝ] Coords g
  q : Vec M.s →ₗ[ℝ] Coords l
  r : Vec M.s →ₗ[ℝ] Coords d
  hu : ∀ x, u x ∈ M.privateSpace o.k o.j free
  hv : ∀ x, v x ∈ M.privateSpace o.k o.i free
  ht : ∀ x, t x ∈ M.side o.k free
  pu : ∀ x, p (M.F (u x)) = x
  qv : ∀ x, q (M.F (v x)) = x
  rt : ∀ x y z, r (M.F (u x + v y + t z)) = z

variable {M : Model} {o : Order3} {free : Bool} {g l d : ℕ} {T : Submodule ℝ (Vec M.s)}

theorem twoChart
    (hd : Disjoint (M.privateTarget o.k o.j free ⊔ M.privateTarget o.k o.i free) T)
    (ht : M.privateTarget o.k o.j free ⊔ M.privateTarget o.k o.i free ⊔ T = M.sideTarget o.k free) :
    Nonempty (M.TwoChart o free (M.privateRank o.k o.j free) (M.privateRank o.k o.i free)
      (finrank ℝ T)) := by
  obtain ⟨u,p,hu,hu',hp⟩ := lift_coords (f := M.F) (P := M.privateSpace o.k o.j free) le_rfl
  obtain ⟨v,q,hv,hv',hq⟩ := lift_coords (f := M.F) (P := M.privateSpace o.k o.i free) le_rfl
  obtain ⟨t,s,ht,ht',hs⟩ := lift_coords (f := M.F) (P := M.side o.k free)
    (show T ≤ M.sideTarget o.k free from le_sup_right.trans_eq ht)
  obtain ⟨r,hr,hr'⟩ := subspace_projection hd
  refine ⟨u,v,t,p,q,s.comp r,hu,hv,ht,hp,hq,fun x y z => ?_⟩
  erw [LinearMap.comp_apply,map_add M.F,map_add M.F,map_add r,hr _ (Submodule.add_mem_sup (hu' x) (hv' y)),
    zero_add,hr' _ (ht' z),hs]

namespace TwoChart

structure Bound (C : M.TwoChart o free g l d) (K : ℝ) : Prop where
  pos : 0 < K
  u : ∀ x, ‖C.u x‖ ≤ K * ‖x‖
  v : ∀ x, ‖C.v x‖ ≤ K * ‖x‖
  t : ∀ x, ‖C.t x‖ ≤ K * ‖x‖
  p : ∀ x, ‖C.p x‖ ≤ K * ‖x‖
  q : ∀ x, ‖C.q x‖ ≤ K * ‖x‖
  r : ∀ x, ‖C.r x‖ ≤ K * ‖x‖

theorem bound (C : M.TwoChart o free g l d) : ∃ K : ℝ, C.Bound K := by
  obtain ⟨a,ha,h₁⟩ := upper_linear C.u
  obtain ⟨b,hb,h₂⟩ := upper_linear C.v
  obtain ⟨c,hc,h₃⟩ := upper_linear C.t
  obtain ⟨e,he,h₄⟩ := upper_linear C.p
  obtain ⟨f,hf,h₅⟩ := upper_linear C.q
  obtain ⟨j,hj,h₆⟩ := upper_linear C.r
  refine ⟨a+b+c+e+f+j,by positivity,fun x => (h₁ x).trans ?_,fun x => (h₂ x).trans ?_,
    fun x => (h₃ x).trans ?_,fun x => (h₄ x).trans ?_,fun x => (h₅ x).trans ?_,
    fun x => (h₆ x).trans ?_⟩
  all_goals exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end TwoChart
end Model
end ThreeSensors
