module

public import Solution.LocalField

/-! A rational-linear report for each sensor on copies of the actual
graph over the number field. No distribution is used in this step. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

abbrev Data (M : Model) (K : FieldOfData) := (i : Sensor) → Fin (M.m i) → K
abbrev Target (M : Model) (K : FieldOfData) := Fin M.s → K
abbrev Batch (M : Model) (K : FieldOfData) (l : ℕ) := (i : Sensor) → Samples M K l i

def readings (M : Model) (K : FieldOfData) : Data M K →ₗ[K] Readings M.m :=
  LinearMap.piMap fun i => embed K (M.m i)

def layer {M : Model} {K : FieldOfData} {l : ℕ} (x : Batch M K l) (j : Fin l) :
    Data M K := fun i => x i j

def solution (M : Model) (K : FieldOfData) (x : Data M K) (v : Target M K) : Prop :=
  (readings M K x,embed K _ v) ∈ M.graph

structure Exact (M : Model) (K : FieldOfData) (l : ℕ) (a : Triple) where
  size : Sensor → ℕ
  send : ∀ i, Samples M K l i →ₗ[ℚ] (Fin (size i) → ℚ)
  budget : ∀ i, (size i : ℝ) ≤ l * (finrank ℚ K : ℝ) * a i
  recover : ∀ (x : Batch M K l) (v : Fin l → Target M K),
    (∀ j, solution M K (layer x j) (v j)) → (∀ i, send i (x i) = 0) → v = 0

variable {K : FieldOfData} {M : Model} {N : Counts} {l k : ℕ} {a : Triple}

theorem sum_many (x : Batch M K l) (m : Fin l) :
    (∑ i, many M K l i (x i)) m = M.A (readings M K (layer x m)) := by
  rw [Finset.sum_apply,← M.sum_localA]
  rfl

theorem Defined.exact_code [FiniteDimensional ℚ K] (h : Defined M K)
    (hl : 0 < l) (hc : Capacity M K l N) (ha : Allocation M K l N a) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Exact M K m a) := by
  obtain ⟨k,hk,T,hT,hi⟩ := h.matrix hc
  have ht : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro v hv
    exact hi v fun m => by rw [LinearMap.mem_ker.mp hv,Pi.zero_apply,map_zero]
  choose s e hs he using fun i => ha.report h T ht i (hT i)
  refine ⟨k*l,Nat.mul_pos hk hl,⟨s,e,hs,fun x v hv hx => ?_⟩⟩
  have hm : ∑ i, many M K (k*l) i (x i) ∈ T.range :=
    Submodule.sum_mem _ fun i _ => he i (x i) (hx i)
  obtain ⟨u,hu⟩ := hm
  have heq (j : Fin (k*l)) : T u j = M.B (embed K M.s (v j)) := by
    rw [hu,sum_many]
    exact (M.A_eq_B_iff _ _).mpr (hv j)
  have hu0 : u = 0 := hi u fun j => by
    rw [heq,← LinearMap.mem_ker,M.ker_D]
    exact ⟨_,rfl⟩
  funext j
  apply embed_injective K _
  apply M.injective_B
  rw [← heq,hu0]; simp

end ThreeSensors.FieldCode
