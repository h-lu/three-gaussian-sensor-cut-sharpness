module

public import Solution.Array
public import Solution.Program

/-! Integer multiplicities and the rational input space for the block lemma. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

structure Counts where
  n : Block → ℕ
  t : ℕ

namespace Counts
variable (N : Counts)

abbrev Dom := ((S : Block) → Fin (N.n S) → ℚ) × (Fin N.t → ℚ × ℚ)

def ordinaryPart (J : Finset Block) (S : Block) : Submodule ℚ (Fin (N.n S) → ℚ) :=
  if S ∈ J then ⊤ else ⊥

def box (J : Finset Block) (E : Plane) : Submodule ℚ N.Dom :=
  (Submodule.pi Set.univ (N.ordinaryPart J)).prod (Blowup.power E N.t)

theorem mem_box {J : Finset Block} {E : Plane} {v : N.Dom} :
    v ∈ N.box J E ↔ (∀ S ∉ J, v.1 S = 0) ∧ ∀ j, v.2 j ∈ E := by
  simp only [box,Submodule.mem_prod,Submodule.mem_pi,Set.mem_univ,forall_const,Blowup.mem_power]
  exact and_congr (forall_congr' fun S => by by_cases h : S ∈ J <;> simp [ordinaryPart,h]) Iff.rfl

theorem dim_box (J : Finset Block) (E : Plane) :
    finrank ℚ (N.box J E) = (∑ S ∈ J, N.n S) + N.t * finrank ℚ E := by
  let L := LinearMap.piMap fun S => (N.ordinaryPart J S).subtype
  have hl : Function.Injective L := fun _ _ e => funext fun i => Subtype.ext (congrFun e i)
  have he : L.range = Submodule.pi Set.univ (N.ordinaryPart J) := by
    ext v
    exact ⟨by rintro ⟨x,rfl⟩; exact Submodule.mem_pi.mpr fun S _ => (x S).property,
      fun h => ⟨fun S => ⟨v S,Submodule.mem_pi.mp h S trivial⟩,rfl⟩⟩
  rw [box,(Submodule.prodEquiv _ _).finrank_eq,finrank_prod,Blowup.dim_power,← he,
    LinearMap.finrank_range_of_inj hl,finrank_pi_fintype]
  congr 1
  rw [← Fintype.sum_ite_mem J]
  apply Finset.sum_congr rfl
  intro S _
  unfold ordinaryPart
  by_cases hs : S ∈ J
  · rw [ite_eq_left hs,ite_eq_left hs,finrank_top,finrank_pi,Fintype.card_fin]
  · rw [ite_eq_right hs,ite_eq_right hs,finrank_bot]

open Classical in
def active (V : Submodule ℚ N.Dom) : Finset Block :=
  Finset.univ.filter fun S => ∃ v ∈ V, ∃ j, v.1 S j ≠ 0

theorem mem_active {V : Submodule ℚ N.Dom} {S : Block} : S ∈ N.active V ↔
    ∃ v ∈ V, ∃ j, v.1 S j ≠ 0 := by
  classical
  simp [active]

def dirs (V : Submodule ℚ N.Dom) : Plane :=
  Submodule.span ℚ {c | ∃ v ∈ V, ∃ j, c = v.2 j}

theorem dim_le (V : Submodule ℚ N.Dom) :
    finrank ℚ V ≤ (∑ S ∈ N.active V, N.n S) + N.t * finrank ℚ (N.dirs V) := by
  rw [← N.dim_box]
  apply Submodule.finrank_mono
  intro v hv
  refine (N.mem_box).mpr ⟨fun S hs => funext fun j => ?_,
    fun j => Submodule.subset_span ⟨v,hv,j,rfl⟩⟩
  exact by_contra fun h => hs (N.mem_active.mpr ⟨v,hv,j,h⟩)

def direction (i : Sensor) : ℚ × ℚ :=
  if i = 0 then (1,0) else if i = 1 then (0,1) else (1,1)

theorem direction_ne (i : Sensor) : direction i ≠ 0 := by
  fin_cases i <;> norm_num [direction,Prod.ext_iff]

def blocks (i : Sensor) : Finset Block := Finset.univ.filter fun S => i ∈ S.val

@[simp] theorem mem_blocks {i : Sensor} {S : Block} : S ∈ blocks i ↔ i ∈ S.val := by
  simp [blocks]

def localPart (i : Sensor) : Submodule ℚ N.Dom :=
  N.box (blocks i) (Submodule.span ℚ {direction i})

theorem dim_local (i : Sensor) :
    finrank ℚ (N.localPart i) = (∑ S : Block, if i ∈ S.val then N.n S else 0) + N.t := by
  rw [localPart,N.dim_box,finrank_span_singleton (direction_ne i),mul_one,blocks,
    Finset.sum_filter]

end Counts
end ThreeSensors.FieldCode
