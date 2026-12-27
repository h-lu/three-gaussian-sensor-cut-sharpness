module

public import Solution.StableMeet

/-! Dimension and fiber formulas for controlled draws in arbitrary real
finite-dimensional spaces. No topology is required on the codomain. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp.Series
variable {s : World} {E F G : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  (X Y : Series s E)

theorem zero_image {f : E →ₗ[ℝ] F} (h : ∀ i a, f (X.X i a) = 0) :
    (X.map f).ent = 0 := by
  apply Label.h_zero
  intro i _ a b _
  exact (h i a).trans (h i b).symm

theorem lower_sum (f : E →ₗ[ℝ] F) :
    (X.map f).ent + Y.ent ≤ (X.plus Y).ent + (Y.map f).ent := by
  linarith only [X.map_gain Y f,(X.map f).le_plus (Y.map f)]

theorem fiber [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] F) :
    X.ent ≤ (X.map f).ent + finrank ℝ f.ker := by
  obtain ⟨g,hg⟩ := (LinearMap.id (R := ℝ) (M := f.ker)).exists_extend
  have he : X.ent ≤ (X.map f).ent + (X.map g).ent := by
    apply X.observe_pair (u := LinearMap.id)
    intro x hx hz
    let y : f.ker := ⟨x,hx⟩
    have h : g x = y := DFunLike.congr_fun hg y
    exact congrArg Subtype.val (h.symm.trans hz)
  exact he.trans (add_le_add le_rfl (X.map g).upper)

theorem rank_le [FiniteDimensional ℝ E] (f : E →ₗ[ℝ] F) :
    (X.map f).ent ≤ finrank ℝ f.range := by
  have h := (X.map f.rangeRestrict).ent_inj f.range.injective_subtype
  exact h.trans_le (X.map f.rangeRestrict).upper

theorem full_rank [FiniteDimensional ℝ E] (h : X.ent = finrank ℝ E) (f : E →ₗ[ℝ] F) :
    (X.map f).ent = finrank ℝ f.range := by
  have he := X.fiber f
  rw [h,← f.finrank_range_add_finrank_ker,Nat.cast_add] at he
  exact le_antisymm (X.rank_le _) (le_of_add_le_add_right he)

theorem grid_map_ent [FiniteDimensional ℝ E] (s : World) (P : Submodule ℝ E) (f : E →ₗ[ℝ] F) :
    ((grid s P).map f).ent = finrank ℝ (P.map f) := by
  rw [grid,map_map,(full s P).full_rank (ent_full _ _),LinearMap.range_comp,Submodule.range_subtype]

theorem grid_ker [FiniteDimensional ℝ E] (s : World) {P : Submodule ℝ E} {f : E →ₗ[ℝ] F}
    (hk : f.ker = P) : ((grid s P).map f).ent = 0 := by
  apply zero_image
  intro i a
  apply LinearMap.mem_ker.mp
  rw [hk]
  exact ((full s P).X i a).property

theorem plus_grid_ker [FiniteDimensional ℝ E] {P : Submodule ℝ E} {f : E →ₗ[ℝ] F}
    (hk : f.ker = P) :
    (X.plus (grid s P)).ent = (X.map f).ent + finrank ℝ P := by
  have h₁ := X.lower_sum (grid s P) f
  rw [ent_grid,grid_ker _ hk,add_zero] at h₁
  have h₂ := (X.plus (grid s P)).fiber f
  rw [map_plus,hk] at h₂
  have h₃ := (X.map f).plus_le ((grid s P).map f)
  rw [grid_ker _ hk,add_zero] at h₃
  exact le_antisymm (h₂.trans (add_le_add h₃ le_rfl)) h₁

theorem plus_grid [FiniteDimensional ℝ E] (P : Submodule ℝ E) :
    (X.plus (grid s P)).ent = (X.map P.mkQ).ent + finrank ℝ P :=
  X.plus_grid_ker P.ker_mkQ

theorem below_grid [FiniteDimensional ℝ E] (P : Submodule ℝ E) :
    X.Below (grid s P) ↔ (X.map P.mkQ).ent = 0 := by
  rw [Below,plus_grid,ent_grid,add_eq_right]

theorem grid_stable [FiniteDimensional ℝ E] (s : World) (P : Submodule ℝ E) :
    (grid s P).Stable := ((grid s P).below_grid P).mpr (grid_ker s P.ker_mkQ)

theorem below_grid_of_mem [FiniteDimensional ℝ E] {P : Submodule ℝ E}
    (h : ∀ i a, X.X i a ∈ P) : X.Below (grid s P) :=
  (X.below_grid P).mpr (X.zero_image fun i a => (Submodule.Quotient.mk_eq_zero _).mpr (h i a))

theorem below_grid_map [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F) :
    (X.map f).Below (grid s f.range) :=
  (X.map f).below_grid_of_mem (fun _ _ => LinearMap.mem_range_self _ _)

theorem grid_map [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (s : World) (P : Submodule ℝ E) (f : E →ₗ[ℝ] F) :
    ((grid s P).map f).Same (grid s (P.map f)) := by
  apply Below.same
  · apply below_grid_of_mem
    exact fun i a => ⟨_,((full s P).X i a).property,rfl⟩
  rw [ent_grid,grid_map_ent]

theorem full_below [FiniteDimensional ℝ E] {Y : Series s E} (hy : Y.ent = finrank ℝ E) :
    X.Below Y := below_of_le ((X.plus Y).upper.trans_eq hy.symm)

theorem grid_mono [FiniteDimensional ℝ E] (s : World) {P Q : Submodule ℝ E} (hp : P ≤ Q) :
    (grid s P).Below (grid s Q) :=
  (grid s P).below_grid_of_mem (fun i a => hp ((full s P).X i a).property)

end ThreeSensors.Asymp.Series
