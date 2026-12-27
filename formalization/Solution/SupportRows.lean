module

public import Solution.RelationError

/-! The domain of field-valued solutions is cut out by finitely many
rows. The target is a linear map there and extends to all inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable {M : Model} {K : FieldOfData}

theorem solution.add {x y : Data M K} {u v : Target M K}
    (h : solution M K x u) (h' : solution M K y v) : solution M K (x+y) (u+v) := by
  unfold solution
  rw [map_add,map_add]
  exact add_mem h h'

theorem solution.smul {x : Data M K} {u : Target M K}
    (h : solution M K x u) (c : K) : solution M K (c • x) (c • u) := by
  unfold solution
  rw [map_smul,map_smul]
  exact M.graph.smul_of_tower_mem c h

theorem solution.unique {x : Data M K} {u v : Target M K}
    (h : solution M K x u) (h' : solution M K x v) : u = v :=
  embed_injective K _ (M.injective_B (((M.A_eq_B_iff _ _).mpr h).symm.trans
    ((M.A_eq_B_iff _ _).mpr h')))

theorem Defined.solution (h : Defined M K) (x : M.X) (p : ℝ →ₗ[K] K) :
    solution M K (observe p x.val) (extract p _ (M.F x)) :=
  h p (x.val,M.F x) ⟨x,rfl⟩

def domain (M : Model) (K : FieldOfData) : Submodule K (Data M K) where
  carrier := {x | ∃ v, solution M K x v}
  zero_mem' := ⟨0,by unfold solution; rw [map_zero,map_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,hu.add hv⟩
  smul_mem' := by
    rintro c x ⟨u,hu⟩
    exact ⟨_,hu.smul c⟩

theorem target_extension (M : Model) (K : FieldOfData) :
    ∃ J : Data M K →ₗ[K] Target M K, ∀ x ∈ domain M K, solution M K x (J x) := by
  choose v hv using fun x : domain M K => (show ∃ y, solution M K x.val y from x.property)
  let j : domain M K →ₗ[K] Target M K :=
    { toFun := v
      map_add' := fun x y => (hv (x+y)).unique ((hv x).add (hv y))
      map_smul' := fun c x => (hv (c • x)).unique ((hv x).smul c) }
  obtain ⟨J,hJ⟩ := j.exists_extend
  refine ⟨J,fun x hx => ?_⟩
  have he : J x = v ⟨x,hx⟩ := DFunLike.congr_fun hJ ⟨x,hx⟩
  rw [he]
  exact hv ⟨x,hx⟩

def target (M : Model) (K : FieldOfData) := (target_extension M K).choose

theorem solution_target {x : Data M K} (hx : x ∈ domain M K) :
    solution M K x (target M K x) := (target_extension M K).choose_spec _ hx

def targetRow (M : Model) (K : FieldOfData) (j : Fin M.s) : Data M K →ₗ[K] K :=
  (LinearMap.proj j).comp (target M K)

abbrev Row (M : Model) (K : FieldOfData) := Fin (finrank K (Data M K ⧸ domain M K))

def checkRow (M : Model) (K : FieldOfData) (i : Row M K) : Data M K →ₗ[K] K :=
  ((finBasis K _).coord i).comp (domain M K).mkQ

theorem mem_domain {x : Data M K} : x ∈ domain M K ↔ ∀ i, checkRow M K i x = 0 := by
  rw [← Submodule.Quotient.mk_eq_zero]
  let e := (finBasis K (Data M K ⧸ domain M K)).equivFun
  constructor
  · intro h i
    change e (Submodule.Quotient.mk x) i = 0
    rw [h,map_zero]
    rfl
  · intro h
    apply e.injective
    rw [map_zero]
    exact funext h

theorem Defined.matches_check (h : Defined M K) (x : M.X) (i : Row M K) :
    Matches (checkRow M K i) x.val 0 := by
  intro p
  rw [map_zero]
  exact mem_domain.mp (show observe p x.val ∈ domain M K from ⟨_,h.solution x p⟩) i

theorem Defined.matches_target (h : Defined M K) (x : M.X) (j : Fin M.s) :
    Matches (targetRow M K j) x.val (M.F x j) := by
  intro p
  have ht : observe p x.val ∈ domain M K := ⟨_,h.solution x p⟩
  exact congrFun ((solution_target ht).unique (h.solution x p)) j

end ThreeSensors.FieldCode
