module

public import Solution.FieldData

/-! Finite families of real coordinates can be reconstructed simultaneously
from finitely many linear functionals over the coefficient field. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable (K : FieldOfData) {M : Model}

theorem expansion {ι : Type} [Finite ι] (r : ι → ℝ) :
    ∃ (d : ℕ) (c : Fin d → ℝ) (p : Fin d → ℝ →ₗ[K] K),
      ∀ i, (∑ j, c j * (p j (r i) : ℝ)) = r i := by
  let V := Submodule.span K (Set.range r)
  have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range r)
  let b := finBasis K V
  choose p hp using fun j => (b.coord j).exists_extend
  refine ⟨_,fun j => (b j : ℝ),p,fun i => ?_⟩
  let v : V := ⟨r i,Submodule.subset_span (Set.mem_range_self i)⟩
  calc
    _ = ∑ j, V.subtype ((b.repr v) j • b j) := by
      apply Finset.sum_congr rfl
      intro j _
      have he : p j (r i) = (b.repr v) j := DFunLike.congr_fun (hp j) v
      rw [he,mul_comm]
      rfl
    _ = r i := by rw [← map_sum,b.sum_repr]; rfl

theorem vector_expansion {m : ℕ} (x : Vec m) :
    ∃ (d : ℕ) (c : Fin d → ℝ) (p : Fin d → ℝ →ₗ[K] K),
      (∑ j, c j • part (p j) m x) = x := by
  obtain ⟨d,c,p,h⟩ := expansion K fun i => x i
  refine ⟨d,c,p,?_⟩
  ext i
  simpa using h i

theorem graph_expansion (z : Readings M.m × Vec M.s) :
    ∃ (d : ℕ) (c : Fin d → ℝ) (p : Fin d → ℝ →ₗ[K] K),
      (∑ j, c j • transform M (p j) z) = z := by
  let r : ((Σ i, Fin (M.m i)) ⊕ Fin M.s) → ℝ :=
    Sum.elim (fun t => z.1 t.1 t.2) fun k => z.2 k
  obtain ⟨d,c,p,h⟩ := expansion K r
  refine ⟨d,c,p,?_⟩
  ext i k
  · simp only [Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,
      WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply]
    exact h (.inl ⟨i,k⟩)
  · simp only [Prod.snd_sum,Prod.smul_snd,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply]
    exact h (.inr i)

theorem span_dim {E : Type} [AddCommGroup E] [Module ℝ E] (V : Submodule K E)
    [FiniteDimensional K V] : finrank ℝ (Submodule.span ℝ (V : Set E)) ≤ finrank K V := by
  let v := V.subtype ∘ finBasis K V
  have he : Submodule.span K (Set.range v) = V := by
    rw [show Set.range v = V.subtype '' Set.range (finBasis K V) from Set.range_comp _ _,
      Submodule.span_image,Basis.span_eq,Submodule.map_top,Submodule.range_subtype]
  have ht : Submodule.span ℝ (V : Set E) = Submodule.span ℝ (Set.range v) :=
    (congrArg (fun U : Submodule K E => Submodule.span ℝ (U : Set E)) he.symm).trans
      (Submodule.span_span_of_tower K ℝ _)
  rw [ht]
  exact (finrank_range_le_card (R := ℝ) v).trans_eq (Fintype.card_fin _)

end ThreeSensors.FieldCode
