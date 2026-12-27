module

public import Solution.JointLine

/-! Simultaneous rational pencil inequalities from labeled perturbations.
Every line is tested in the original equation space. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
open Series Uncertainty

variable {s : World} {E F G : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

theorem Series.zero_pair (T : Series s E) {f : E →ₗ[ℝ] F} {g : E →ₗ[ℝ] G}
    (h₁ : (T.map f).ent = 0) (h₂ : (T.map g).ent = 0) : (T.map (f.prod g)).ent = 0 :=
  le_antisymm ((T.pair_le f g).trans_eq (by rw [h₁,h₂,add_zero])) (nonneg _)

variable {M : Model}

theorem mixed_below {T : Series s E} {A B : E →ₗ[ℝ] M.EquationSpace}
    (h₁ : (T.map A).Below (grid s (M.U 0))) (h₂ : (T.map B).Below (grid s (M.U 1)))
    (h₃ : (T.map (A+B)).Below (grid s (M.U 2))) (t : ℚ) :
    (T.map (A + (t:ℝ) • B)).Below (grid s (M.mixed (slope t))) := by
  let f := (M.U 0).mkQ.comp A
  let g := (M.U 1).mkQ.comp B
  let k := (M.U 2).mkQ.comp (A+B)
  have hx : (T.map f).ent = 0 := ((T.map A).below_grid _).mp h₁
  have hy : (T.map g).ent = 0 := ((T.map B).below_grid _).mp h₂
  have hz : (T.map k).ent = 0 := ((T.map (A+B)).below_grid _).mp h₃
  rw [below_grid,map_map]
  refine le_antisymm ((T.observe_le (f := (f.prod g).prod k) ?_).trans_eq
    (T.zero_pair (T.zero_pair hx hy) hz)) (nonneg _)
  intro x he
  have ha : A x ∈ M.U 0 := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst
    (congrArg Prod.fst he))
  have hb : B x ∈ M.U 1 := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd
    (congrArg Prod.fst he))
  have hc : A x + B x ∈ M.U 2 := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd he)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  apply M.pencil_le (c := (1,t)) (Submodule.subset_span (Set.mem_singleton _))
  exact ⟨⟨(A x,B x),ha,hb,hc⟩,by simp [Model.pencil_apply]⟩

theorem entropy_lines (Y : Sensor → Series s M.EquationSpace) (hy : ∀ i, (Y i).Stable)
    (hu : ∀ i, (Y i).Below (grid s (M.U i))) :
    (geometry s M).Lines (fun i => of (Y i) (hy i)) := by
  intro t
  obtain ⟨T,A,B,hT,hA,hB,hC,hD⟩ := joint_line (hy 0) (hy 1) (hy 2)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := core_line hT t (hy 0) (hy 1) (hy 2) hA hB hC
  let W := T.map (A + (t:ℝ) • B)
  refine ⟨of W (hT.map _),?_,?_,?_⟩
  · rw [Dimension.core,sup_of,sup_of,sup_of]
    exact le_inf (le_inf (of_le.mpr h₁) (of_le.mpr h₂)) (of_le.mpr h₃)
  · exact (of_le (hy := grid_stable s _)).mpr (mixed_below (hA.trans (hu 0)) (hB.trans (hu 1)) (hC.trans (hu 2)) t)
  · rw [Dimension.part,sup_of,inf_of,sup_of]
    exact of_le.mpr (hD.trans h₄)

end ThreeSensors.Asymp
