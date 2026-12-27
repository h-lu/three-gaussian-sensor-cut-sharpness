module

public import Solution.TwoReports
public import Solution.Cuts

/-! The two residual models of §8. With full side information restrict the
variations to the kernel of that reading. With a zero leading rate keep X. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model

variable (M : Model) (k l : Sensor) (free : Bool)

def sideKernel : Submodule ℝ (Vec (M.m k)) := if free then ⊥ else ⊤

def side : Submodule ℝ M.X := (M.sideKernel k free).comap (M.reading k)

def sideRate : ℝ := if free then M.m k else 0

def sideCharge (a : Triple) (k : Sensor) (free : Bool) : ℝ := if free then 0 else a k

def privateSpace := M.side k free ⊓ (M.reading l).ker

def privateTarget := (M.privateSpace k l free).map M.F

def privateRank := finrank ℝ (M.privateTarget k l free)

def sideTarget := (M.side k free).map M.F

theorem sideRate_nonneg : 0 ≤ M.sideRate k free := by unfold sideRate; split <;> simp

theorem sideRate_dim :
    (M.m k : ℝ) = M.sideRate k free + finrank ℝ (M.sideKernel k free) := by
  cases free <;> simp [sideRate,sideKernel]
  · erw [finrank_top,finrank_vec]
  · erw [finrank_bot]

theorem side_of_free (x : M.X) : x ∈ M.side k true ↔ M.reading k x = 0 := by
  simp [side,sideKernel]

@[simp] theorem side_of_zero : M.side k false = ⊤ := by simp [side,sideKernel]

theorem private_le : M.privateTarget k l free ≤ M.sideTarget k free :=
  Submodule.map_mono inf_le_left

variable (o : Order3)

def Determines : Prop := ∀ x ∈ M.side o.k free,
  M.reading o.i x = 0 → M.reading o.j x = 0 → M.F x = 0

theorem determines_free : M.Determines true o := by
  intro x hx hi hj
  have hk := (M.side_of_free o.k _).mp hx
  have he : x = 0 := by
    apply Subtype.ext
    funext l
    rcases o.cases l with rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact hk
  rw [he,map_zero]

theorem determines_zero (h : M.cutRank {o.k} = 0) : M.Determines false o := by
  intro x _ hi hj
  have hx : x ∈ M.variations {o.k} := by
    apply (M.mem_variations_iff _ x).mpr
    intro l hl
    rcases o.cases l with rfl|rfl|rfl
    · exact hi
    · exact hj
    · simp at hl
  have ht : (M.variations {o.k}).map M.F = ⊥ := Submodule.finrank_eq_zero.mp h
  have hz : M.F x ∈ (M.variations {o.k}).map M.F := ⟨x,hx,rfl⟩
  rwa [ht,Submodule.mem_bot] at hz

theorem determines_of_cuts {a : Triple} (h : a ∈ M.cuts) (hz : a o.k = 0) :
    M.Determines false o := by
  have hh := h {o.k}
  rw [Finset.sum_singleton,hz] at hh
  exact M.determines_zero o (Nat.eq_zero_of_le_zero (by exact_mod_cast hh))

theorem privateSpace_eq :
    M.privateSpace o.k o.j free =
      M.variations (if free then {o.i} else {o.i,o.k}) := by
  ext x
  rw [M.mem_variations_iff,privateSpace,Submodule.mem_inf,LinearMap.mem_ker]
  cases free
  · simp only [side_of_zero,Submodule.mem_top,true_and,Bool.false_eq_true,↓reduceIte]
    exact ⟨fun hj l hl => by
      rcases o.cases l with rfl|rfl|rfl
      · simp at hl
      · exact hj
      · simp at hl, fun h => h _ (by simp [o.ij.symm,o.jk])⟩
  · rw [side_of_free]
    exact ⟨fun ⟨hk,hj⟩ l hl => by
      rcases o.cases l with rfl|rfl|rfl
      · simp at hl
      · exact hj
      · exact hk, fun h => ⟨h _ (by simp [o.ik.symm]),h _ (by simp [o.ij.symm])⟩⟩

theorem privateRank_eq : M.privateRank o.k o.j free =
    M.cutRank (if free then {o.i} else {o.i,o.k}) := by
  rw [privateRank,privateTarget,M.privateSpace_eq]
  rfl

theorem exists_rest :
    ∃ T : Submodule ℝ (Vec M.s),
      Disjoint (M.privateTarget o.k o.j free ⊔ M.privateTarget o.k o.i free) T ∧
      M.privateTarget o.k o.j free ⊔ M.privateTarget o.k o.i free ⊔ T = M.sideTarget o.k free :=
  relative_complement (sup_le (M.private_le _ _ _) (M.private_le _ _ _))

end ThreeSensors.Model
