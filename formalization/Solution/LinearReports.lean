module

public import Solution.SubspaceWeights

/-! Any three local linear reports from which the target is recoverable give
a feasible budget. Ambient kernel directions invisible under A are harmless. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors

theorem total_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {V : Sensor → Submodule ℝ E} {z : E}
    (hz : z ∈ Dimension.total (V 0) (V 1) (V 2)) :
    ∃ f : Sensor → E, (∀ i, f i ∈ V i) ∧ ∑ i, f i = z := by
  obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hu
  let f : Sensor → E := ![x,y,w]
  refine ⟨f,?_,by rw [Fin.sum_univ_three]; rfl⟩
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ]
  exact ⟨hx,hy,hw,fun i => Fin.elim0 i⟩

theorem codim_image_le {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) (K : Submodule ℝ E) :
    finrank ℝ f.range + finrank ℝ K ≤ finrank ℝ E + finrank ℝ (K.map f) := by
  have h := rank_on f K
  have h' := f.finrank_range_add_finrank_ker
  have h'' := Submodule.finrank_mono (show K ⊓ f.ker ≤ f.ker from inf_le_right)
  omega

namespace Model
variable {M : Model} {a : Triple}

theorem program_of_kernels (ha : 0 ≤ a) (K : (i : Sensor) → Submodule ℝ (Vec (M.m i)))
    (hr : ∀ i, (M.m i : ℝ) ≤ a i + finrank ℝ (K i))
    (h : ∀ x : M.X, (∀ i, M.reading i x ∈ K i) → M.F x = 0) : a ∈ M.program := by
  let V i := (K i).map (M.localA i)
  refine program_of_subspaces (V := V) ha (fun i => LinearMap.map_le_range) ?_ ?_
  · apply Submodule.disjoint_def.mpr
    rintro z hz ⟨y,rfl⟩
    obtain ⟨f,hf,he⟩ := total_mem (V := V) hz
    choose x hx hfx using (fun i => (Submodule.mem_map.mp (hf i)))
    have hh : M.A x = M.B y := by
      rw [← M.sum_localA]
      exact (Finset.sum_congr rfl fun i _ => hfx i).trans he
    obtain ⟨x,rfl,rfl⟩ := M.mem_graph_iff.mp ((M.A_eq_B_iff _ _).mp hh)
    rw [h x hx,map_zero]
  · intro i
    have hl := codim_image_le (M.localA i) (K i)
    rw [range_localA,finrank_vec] at hl
    have hl' : (finrank ℝ (M.U i) : ℝ) + finrank ℝ (K i) ≤
        M.m i + (finrank ℝ (V i) : ℝ) := by exact_mod_cast hl
    linarith [hr i]

theorem program_of_reports {E : Sensor → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (ha : 0 ≤ a) (f : (i : Sensor) → Vec (M.m i) →ₗ[ℝ] E i)
    (hr : ∀ i, (finrank ℝ (f i).range : ℝ) ≤ a i)
    (h : ∀ x : M.X, (∀ i, f i (M.reading i x) = 0) → M.F x = 0) : a ∈ M.program := by
  refine program_of_kernels ha (fun i => (f i).ker) (fun i => ?_) h
  have he := (f i).finrank_range_add_finrank_ker
  rw [finrank_vec] at he
  rw [← congrArg (Nat.cast : ℕ → ℝ) he,Nat.cast_add]
  exact add_le_add_left (hr i) _

end Model
end ThreeSensors
