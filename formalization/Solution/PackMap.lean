module

public import Solution.Pack
public import Solution.EntropyWeights

/-! Linear maps of a product of three independent samples. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp.Series
variable {s : World} {E F : Sensor → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  [∀ i, AddCommGroup (F i)] [∀ i, Module ℝ (F i)]

def byCoord (f : ∀ i, E i →ₗ[ℝ] F i) :
    ((i : Sensor) → E i) →ₗ[ℝ] ((i : Sensor) → F i) :=
  LinearMap.pi fun i => (f i).comp (coord E i)

theorem byCoord_apply (f : ∀ i, E i →ₗ[ℝ] F i) (x : (i : Sensor) → E i) (i : Sensor) :
    byCoord f x i = f i (x i) := rfl

theorem pack_byCoord (X : ∀ i, Series s (E i)) (f : ∀ i, E i →ₗ[ℝ] F i) :
    ((pack X).map (byCoord f)).ent = ∑ i, ((X i).map (f i)).ent := by
  let g := ((f 0).prodMap (f 1)).prodMap (f 2)
  have he : (byCoord f).comp (combine E) = (combine F).comp g := by
    apply LinearMap.ext
    intro p
    funext j
    rw [LinearMap.comp_apply,LinearMap.comp_apply,byCoord_apply]
    fin_cases j
    · change f 0 (combine E p 0) = combine F (g p) 0
      rw [combine0,combine0]; rfl
    · change f 1 (combine E p 1) = combine F (g p) 1
      rw [combine1,combine1]; rfl
    · change f 2 (combine E p 2) = combine F (g p) 2
      rw [combine2,combine2]; rfl
  rw [pack,map_map,he,← map_map,ent_inj _ combine_injective]
  unfold g triple
  rw [map_prod,map_prod,ent_prod,ent_prod,Fin.sum_univ_three]

variable {G : Type} [AddCommGroup G] [Module ℝ G]

def addThree (Z : Sensor → Series s G) := ((Z 0).plus (Z 1)).plus (Z 2)

theorem addThree_below {Z T : Sensor → Series s G} (h : ∀ i, (Z i).Below (T i)) :
    (addThree Z).Below (addThree T) := ((h 0).pair (h 1)).pair (h 2)

theorem addThree_le {Z : Sensor → Series s G} {T : Series s G} (h : ∀ i, (Z i).Below T) :
    (addThree Z).Below T := ((h 0).plus (h 1)).plus (h 2)

theorem below_addThree {Z : Sensor → Series s G} {T : Series s G} (i : Sensor)
    (h : T.Below (Z i)) : T.Below (addThree Z) := by
  fin_cases i
  · exact (h.more (Z 1)).more (Z 2)
  · exact (h.more' (Z 0)).more (Z 2)
  · exact h.more' ((Z 0).plus (Z 1))

theorem pack_linear (X : ∀ i, Series s (E i)) (f : ((i : Sensor) → E i) →ₗ[ℝ] G) :
    (pack X).map f =
      addThree (fun i => (X i).map (f.comp (LinearMap.single ℝ E i))) := by
  let k i := f.comp (LinearMap.single ℝ E i)
  have he : f.comp (combine E) = ((k 0).coprod (k 1)).coprod (k 2) := by
    apply LinearMap.ext
    intro p
    simp only [LinearMap.comp_apply,combine,k,LinearMap.coprod_apply,map_add]
  rw [pack,map_map,he]
  rfl

theorem pack_project {Z T : ∀ i, Series s (E i)}
    (f : ((i : Sensor) → E i) →ₗ[ℝ] G)
    (J : Finset Sensor) (P : Submodule ℝ G)
    (h : ∀ i ∉ J, (T i).Below (Z i))
    (hp : ∀ i ∈ J, (f.comp (LinearMap.single ℝ E i)).range ≤ P) [FiniteDimensional ℝ G] :
    ((pack T).map f).Below (((pack Z).map f).plus (grid s P)) := by
  rw [pack_linear,pack_linear]
  apply addThree_le
  intro i
  by_cases hi : i ∈ J
  · apply Below.more'
    exact below_grid_of_mem _ (fun _ _ => hp i hi (LinearMap.mem_range_self _ _))
  · exact (below_addThree (Z := fun j => (Z j).map (f.comp (LinearMap.single ℝ E j))) i
      ((h i hi).map (f.comp (LinearMap.single ℝ E i)))).more (grid s P)

end ThreeSensors.Asymp.Series
