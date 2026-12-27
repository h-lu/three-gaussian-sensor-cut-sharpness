module

public import Solution.FiniteSelection

/-! Selection in terms of the ranks of sums of images. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Separation
variable {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type}

def columns (f : I → Coords d →ₗ[ℝ] E) (ij : I × Fin d) :=
  f ij.1 (Pi.basisFun ℝ (Fin d) ij.2)

theorem span_columns (f : I → Coords d →ₗ[ℝ] E) :
    Submodule.span ℝ (Set.range (columns f)) = ⨆ i, (f i).range := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact Submodule.mem_iSup_of_mem i (LinearMap.mem_range_self (f i) _)
  · apply iSup_le
    intro i
    rintro _ ⟨x,rfl⟩
    rw [← (Pi.basisFun ℝ (Fin d)).sum_repr x,map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩)

theorem rank_columns [Fintype I] (f : I → Coords d →ₗ[ℝ] E) :
    rank (columns f) = finrank ℝ ↥(⨆ i, (f i).range) := by rw [rank,span_columns]

theorem sum_columns [Fintype I] (f : I → Coords d →ₗ[ℝ] E) (t : I × Fin d → ℝ) :
    ∑ ij, t ij • columns f ij = ∑ i, f i (fun j => t (i,j)) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have h := congrArg (f i) ((Pi.basisFun ℝ (Fin d)).sum_repr (fun j => t (i,j)))
  simpa only [map_sum,map_smul,Pi.basisFun_repr] using! h

variable [FiniteDimensional ℝ E] {D : Set (Coords d →ₗ[ℝ] E)} {R : ℝ}

theorem select_maps (hD : D.Finite) (hR : 0 ≤ R) :
    ∃ H : ℝ, 0 < H ∧ ∀ {I W : Type} [Fintype I] {N : ℕ}, 0 < N →
      ∀ {s : Finset W} {f : W → I → Coords d →ₗ[ℝ] E}, (∀ w ∈ s, ∀ i, f w i ∈ D) →
      (∑ w ∈ s, 1 / (N : ℝ)^finrank ℝ ↥(⨆ i, (f w i).range) < 1) →
      ∃ g : I → Coords d, (∀ i, ‖g i‖ ≤ H * N) ∧ ∀ w ∈ s, R < ‖∑ i, f w i (g i)‖ := by
  classical
  let T := D ×ˢ (Set.univ : Set (Fin d))
  have ht : T.Finite := hD.prod (Set.finite_univ)
  let v (p : (Coords d →ₗ[ℝ] E) × Fin d) := p.1 (Pi.basisFun ℝ _ p.2)
  obtain ⟨H,hH,h⟩ := finite_selection (ht.image v) hR
  refine ⟨H,hH,?_⟩
  intro I W inst N hn s f hf hsum
  have hmem (w) (hw : w ∈ s) (p : I × Fin d) : columns (f w) p ∈ v '' T :=
    ⟨(f w p.1,p.2),⟨hf w hw _,Set.mem_univ _⟩,rfl⟩
  obtain ⟨t,ht,he⟩ := h hn (v := fun w => columns (f w)) hmem
    (by simpa only [rank_columns] using hsum)
  refine ⟨fun i j => t (i,j),fun i => ?_,fun w hw => ?_⟩
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ht _
  · rw [← sum_columns]
    exact he w hw

end ThreeSensors.Separation
