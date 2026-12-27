module

public import Solution.BlockGeometry

/-! Increment of the kernel and of each visible quotient image. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model
variable {M : Model} {a : Triple} {U R : Submodule ℝ M.X}

structure Addition (M : Model) (a : Triple) (U R : Submodule ℝ M.X) : Prop where
  core_left : M.core a ≤ U
  left : U ≤ M.F.ker
  core_right : M.core a ≤ R
  right : R ≤ M.F.ker
  inf : U ⊓ R = M.core a
  split : ∀ j, R ≤ M.hidden a j ∨ R ⊓ (U ⊔ M.hidden a j) ≤ M.core a

namespace Addition
variable (b : M.Addition a U R)
include b

theorem dim : (finrank ℝ (U ⊔ R : Submodule ℝ M.X) : ℝ) =
    finrank ℝ U + (finrank ℝ (M.extra a R).range : ℝ) := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq U R
  rw [b.inf] at he
  have hd := M.rank_extra a R b.core_right b.right
  exact_mod_cast (show finrank ℝ (U ⊔ R : Submodule ℝ M.X) =
    finrank ℝ U + finrank ℝ (M.extra a R).range by omega)

theorem detectable (x : R) (hx : x.val ∈ U) : M.extra a R x = 0 := by
  have h : x.val ∈ M.core a := b.inf.le (show x.val ∈ U ⊓ R from ⟨hx,x.property⟩)
  exact (Submodule.Quotient.mk_eq_zero _).mpr h.2

variable {j : Sensor}

theorem new_reading (h : ¬R ≤ M.hidden a j) {v : M.X}
    (hv : v ∈ R) (he : M.exterior a j v ∈ U.map (M.exterior a j)) : v ∈ M.core a := by
  obtain ⟨u,hu,he⟩ := he
  have ht : v-u ∈ M.hidden a j :=
    ⟨M.F.ker.sub_mem (b.right hv) (b.left hu),LinearMap.mem_ker.mpr (by rw [map_sub,he,sub_self])⟩
  exact ((b.split j).resolve_left h)
    ⟨hv,Submodule.mem_sup.mpr ⟨u,hu,v-u,ht,add_sub_cancel _ _⟩⟩

theorem rank_step (h : ¬R ≤ M.hidden a j) :
    M.extDim a (U ⊔ R) j = M.extDim a U j + finrank ℝ (M.extra a R).range := by
  let f := M.exterior a j
  have he : (U ⊔ R) ⊓ f.ker = U ⊓ f.ker := by
    refine le_antisymm ?_ (inf_le_inf_right _ le_sup_left)
    rintro x ⟨hx,hf⟩
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hx
    have hh : f v ∈ U.map f := by
      refine ⟨-u,U.neg_mem hu,?_⟩
      rw [map_neg]
      exact (eq_neg_of_add_eq_zero_left (by rw [add_comm,← map_add]; exact hf)).symm
    exact ⟨U.add_mem hu (b.core_left (b.new_reading h hv hh)),hf⟩
  have hd := rank_on f (U ⊔ R)
  rw [he] at hd
  have hg := b.dim
  have hg' : finrank ℝ (U ⊔ R : Submodule ℝ M.X) =
      finrank ℝ U + finrank ℝ (M.extra a R).range := by exact_mod_cast hg
  have hu := rank_on f U
  unfold extDim
  exact_mod_cast (show finrank ℝ ((U ⊔ R : Submodule ℝ M.X).map f) =
    finrank ℝ (U.map f) + finrank ℝ (M.extra a R).range by omega)

end Addition
end ThreeSensors.Model
