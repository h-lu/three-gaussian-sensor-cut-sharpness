module

public import Solution.ScalarExpansion

/-! Projection of equations and ranks of individual sensors over the field. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable {K : FieldOfData} {M : Model}

def input (M : Model) (K : FieldOfData) (i : Sensor) :
    (Fin (M.m i) → K) →ₗ[K] M.EquationSpace :=
  ((M.localA i).restrictScalars K).comp (embed K _)

abbrev space (M : Model) (K : FieldOfData) (i : Sensor) := (input M K i).range

namespace Defined

variable (h : Defined M K)
include h

theorem on_points (p : ℝ →ₗ[K] K) :
    ∃ T : M.EquationSpace →ₗ[K] M.EquationSpace,
      ∀ z, T (M.graph.mkQ z) = M.graph.mkQ (transform M p z) := by
  let f := M.graph.mkQ.restrictScalars K
  obtain ⟨T,_,hT⟩ := factor_on (f := f) (g := f.comp (transform M p))
    (P := ⊤) (U := ⊤) (fun x _ hx => (Submodule.Quotient.mk_eq_zero _).mpr
      (h p x ((Submodule.Quotient.mk_eq_zero _).mp hx))) (by simp)
  exact ⟨T,fun z => hT z trivial⟩

def proj (p : ℝ →ₗ[K] K) := (h.on_points p).choose

theorem proj_mk (p : ℝ →ₗ[K] K) (z) :
    h.proj p (M.graph.mkQ z) = M.graph.mkQ (transform M p z) := (h.on_points p).choose_spec z

theorem proj_local (p : ℝ →ₗ[K] K) (i : Sensor) (x : Vec (M.m i)) :
    h.proj p (M.localA i x) = input M K i (extract p _ x) := by
  change h.proj p (M.graph.mkQ (Pi.single i x,0)) = M.graph.mkQ (Pi.single i (part p _ x),0)
  rw [h.proj_mk]
  congr 1
  apply Prod.ext
  · change (fun j => part p _ ((Pi.single i x : Readings M.m) j)) = _
    funext j
    by_cases he : j = i
    · subst j; simp
    · simp [he]
  · exact map_zero (part p M.s)

theorem proj_mem (p : ℝ →ₗ[K] K) {i : Sensor} {x : M.EquationSpace} (hx : x ∈ M.U i) :
    h.proj p x ∈ space M K i := by
  obtain ⟨v,rfl⟩ := hx
  exact ⟨_,(h.proj_local p i v).symm⟩

theorem span_proj (x : M.EquationSpace) {V : Submodule ℝ M.EquationSpace}
    (hv : ∀ p : ℝ →ₗ[K] K, h.proj p x ∈ V) : x ∈ V := by
  obtain ⟨z,rfl⟩ := M.graph.mkQ_surjective x
  obtain ⟨d,c,p,he⟩ := graph_expansion K (M := M) z
  rw [← he,map_sum]
  apply Submodule.sum_mem
  intro j _
  rw [map_smul,← h.proj_mk]
  exact V.smul_mem _ (hv _)

theorem dim_space (i : Sensor) : finrank K (space M K i) ≤ finrank ℝ (M.U i) := by
  let N := (input M K i).ker.map (embed K _)
  have hker : (M.localA i).ker ≤ Submodule.span ℝ (N : Set (Vec _)) := by
    intro x hx
    obtain ⟨d,c,p,he⟩ := vector_expansion K x
    rw [← he]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨extract (p j) _ x,LinearMap.mem_ker.mpr ?_,rfl⟩
    rw [← h.proj_local,LinearMap.mem_ker.mp hx,map_zero]
  have hl := (Submodule.finrank_mono hker).trans (span_dim K N)
  have hm : finrank K N ≤ finrank K (input M K i).ker := Submodule.finrank_map_le _ _
  have hr := (M.localA i).finrank_range_add_finrank_ker
  have hs := (input M K i).finrank_range_add_finrank_ker
  rw [Model.range_localA,finrank_vec] at hr
  rw [finrank_pi,Fintype.card_fin] at hs
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left (hl.trans hm) _).trans
    (hs.trans hr.symm).le)

end Defined
end ThreeSensors.FieldCode
