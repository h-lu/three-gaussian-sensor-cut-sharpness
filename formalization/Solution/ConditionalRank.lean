module

public import Solution.EntropyFiber
public import Solution.Pencil

/-! Unlabeled observations of a full-entropy controlled sample. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp.Series
variable {s : World} {E F G : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G] (X : Series s E)

def obs (f : E →ₗ[ℝ] F) : Label X.sample := (X.map f).value

theorem obs_pair (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G) :
    X.obs (f.prod g) = X.obs f ⊓ X.obs g := by
  apply Label.ext
  exact fun _ _ _ _ => Prod.mk.injEq _ _ _ _ |>.to_iff

theorem obs_of_ker {f : E →ₗ[ℝ] F} {g : E →ₗ[ℝ] G} (h : f.ker ≤ g.ker) :
    X.obs f ≤ X.obs g := by
  intro i _ a b he
  exact sub_eq_zero.mp ((map_sub g _ _).symm.trans
    (LinearMap.mem_ker.mp (h (LinearMap.mem_ker.mpr ((map_sub f _ _).trans
      (sub_eq_zero.mpr he))))))

theorem obs_comp (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] G) :
    X.obs f ≤ X.obs (g.comp f) := fun _ _ _ _ he => congrArg g he

variable [FiniteDimensional ℝ E]

theorem H_rank (hx : X.ent = finrank ℝ E) (f : E →ₗ[ℝ] F) :
    (X.obs f).H = finrank ℝ f.range := by
  have he : (X.tagged ⊤).ent = finrank ℝ E :=
    le_antisymm (X.tagged ⊤).upper (hx.ge.trans (X.value.h_le_H X.lab))
  exact (X.tagged ⊤).full_rank he f

theorem h_rank (hx : X.ent = finrank ℝ E) (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G) :
    (X.obs f).h (X.obs g) = finrank ℝ (g.ker.map f) := by
  rw [Label.h_eq,← X.obs_pair,X.H_rank hx,X.H_rank hx]
  have h := (f.prod g).finrank_range_add_finrank_ker
  rw [LinearMap.ker_prod,inf_comm] at h
  have e : finrank ℝ (f.prod g).range = finrank ℝ (g.ker.map f) + finrank ℝ g.range := by
    have := g.finrank_range_add_finrank_ker
    have := rank_on f g.ker
    omega
  rw [e,Nat.cast_add,add_sub_cancel_right]

end ThreeSensors.Asymp.Series
