module

public import Solution.FieldRank
public import Solution.FieldDomain

/-! Individual occurrences supply maps that respect all local coefficient
subspaces. Other maps with the same containment property are harmless. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable (M : Model) (K : FieldOfData) (N : Counts)

def allowed : Submodule ℚ (N.Dom →ₗ[ℚ] M.EquationSpace) where
  carrier := {f | ∀ i, ∀ v ∈ N.localPart i, f v ∈ space M K i}
  zero_mem' := fun _ _ _ => zero_mem _
  add_mem' := fun ha hb i v hv => add_mem (ha i v hv) (hb i v hv)
  smul_mem' := fun c _ ha i v hv => (space M K i).smul_of_tower_mem c (ha i v hv)

variable {M K N}

def ordinaryMap {S : Block} (j : Fin (N.n S)) {x : M.EquationSpace}
    (hx : ordinary M K S x) : allowed M K N := by
  refine ⟨{ toFun := fun v => v.1 S j • x
            map_add' := fun v w => add_smul _ _ _
            map_smul' := fun c v => mul_smul _ _ _ },?_⟩
  intro i v hv
  change v.1 S j • x ∈ space M K i
  by_cases hi : i ∈ S.val
  · exact (space M K i).smul_of_tower_mem _ (hx i hi)
  · have hh := (N.mem_box.mp hv).1 S (mt Counts.mem_blocks.mp hi)
    simp [hh]

theorem mixed_mem {x y : M.EquationSpace} (h : mixed M K x y) (i : Sensor) :
    (Counts.direction i).1 • x + (Counts.direction i).2 • y ∈ space M K i := by
  fin_cases i
  · simpa [Counts.direction] using h.1
  · simpa [Counts.direction] using h.2.1
  · simpa [Counts.direction] using h.2.2

def mixedMap (j : Fin N.t) {x y : M.EquationSpace} (h : mixed M K x y) :
    allowed M K N := by
  refine ⟨{ toFun := fun v => (v.2 j).1 • x + (v.2 j).2 • y
            map_add' := fun v w => by simp [add_smul,add_add_add_comm]
            map_smul' := fun c v => by simp [mul_smul,smul_add] },?_⟩
  intro i v hv
  change (v.2 j).1 • x + (v.2 j).2 • y ∈ space M K i
  obtain ⟨c,he⟩ := Submodule.mem_span_singleton.mp ((N.mem_box.mp hv).2 j)
  rw [← he]
  simpa [smul_add,mul_smul] using (space M K i).smul_of_tower_mem c (mixed_mem h i)

def scale (c : K) (f : allowed M K N) : allowed M K N := by
  refine ⟨c • f.val, fun i v hv => (space M K i).smul_mem c (f.property i v hv)⟩

variable {Y : Type} [AddCommGroup Y] [Module K Y] [Module ℚ Y] [IsScalarTower ℚ K Y]
  (N) (b : M.EquationSpace →ₗ[K] Y) (l : ℕ)

def family : (Fin l → allowed M K N) →ₗ[ℚ] N.Dom →ₗ[ℚ] (Fin l → Y) where
  toFun f := LinearMap.pi fun j => (b.restrictScalars ℚ).comp (f j).val
  map_add' f g := LinearMap.ext fun v => funext fun j => map_add b ((f j).val v) ((g j).val v)
  map_smul' c f := LinearMap.ext fun v => funext fun j => b.map_smul_of_tower c ((f j).val v)

theorem family_apply (f : Fin l → allowed M K N) (v : N.Dom) (j : Fin l) :
    family N b l f v j = b ((f j).val v) := rfl

end ThreeSensors.FieldCode
