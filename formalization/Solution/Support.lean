module

public import Solution.Experiment
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! Passing between a Gaussian on a subspace and its possibly singular ambient law. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace ThreeSensors

section
variable {E F : Type*} [TopologicalSpace E] [MeasurableSpace E]
  [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
  {μ : Measure E} {f : E → F}

theorem mem_support_map (hf : Continuous f) (hm : Measurable f)
    {x : E} (hx : x ∈ μ.support) : f x ∈ (μ.map f).support := by
  rw [Measure.support_eq_forall_isOpen]
  intro s hs hso
  rw [Measure.map_apply hm hso.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp hx _ (hf.continuousAt.preimage_mem_nhds
    (hso.mem_nhds hs))

theorem support_map_surjective (hf : Continuous f) (hm : Measurable f)
    (hs : Function.Surjective f) (h : μ.support = Set.univ) :
    (μ.map f).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨x,rfl⟩ := hs y
  exact mem_support_map hf hm (by rw [h]; trivial)

end

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure E}

omit [FiniteDimensional ℝ F] in
theorem gaussian_linear [IsGaussian μ] (f : E →ₗ[ℝ] F) : IsGaussian (μ.map f) :=
  isGaussian_map f.toContinuousLinearMap

theorem gaussian_linear_mean [IsGaussian μ] (f : E →ₗ[ℝ] F) :
    (∫ x, x ∂μ.map f) = f (∫ x, x ∂μ) := by
  rw [integral_map (f := fun x => x) f.continuous_of_finiteDimensional.measurable.aemeasurable
    measurable_id.aestronglyMeasurable]
  exact f.toContinuousLinearMap.integral_comp_comm (IsGaussian.integrable_id (μ := μ))

theorem gaussian_linear_centered [IsGaussian μ] (h : (∫ x, x ∂μ) = 0) (f : E →ₗ[ℝ] F) :
    (∫ x, x ∂μ.map f) = 0 := by rw [gaussian_linear_mean, h, map_zero]

omit [FiniteDimensional ℝ F] in
theorem support_linear (f : E →ₗ[ℝ] F) (h : μ.support = Set.univ) :
    (μ.map f).support = (f.range : Set F) := by
  have hc := f.continuous_of_finiteDimensional
  have hcl := f.range.isClosed_of_finiteDimensional
  apply Set.Subset.antisymm (Measure.support_subset_of_isClosed hcl ?_)
  · rintro _ ⟨x,rfl⟩
    exact mem_support_map hc hc.measurable (by rw [h]; trivial)
  · exact (ae_map_iff hc.measurable.aemeasurable hcl.measurableSet).mpr
      (Eventually.of_forall fun x => LinearMap.mem_range_self f x)

/-- A supported ambient law determines a unique law on the subtype. The choice
of linear retraction affects neither its distribution nor the mean. -/
theorem restrict_gaussian [IsGaussian μ] (X : Submodule ℝ E)
    (hs : μ.support = (X : Set E)) :
    ∃! ν : Measure X, IsGaussian ν ∧ ν.support = Set.univ ∧ Integrable id ν ∧
      (∫ x, x ∂μ) = X.subtype (∫ x, x ∂ν) ∧ ν.map X.subtype = μ := by
  obtain ⟨r,hr⟩ := X.subtype.exists_leftInverse_of_injective X.ker_subtype
  have hi (x : X) : r (X.subtype x) = x := DFunLike.congr_fun hr x
  have hc := r.continuous_of_finiteDimensional
  have hx := X.subtype.continuous_of_finiteDimensional
  have he : (μ.map r).map X.subtype = μ := by
    rw [Measure.map_map hx.measurable hc.measurable]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    have hh : ∀ᵐ x ∂μ, x ∈ X := by
      change (X : Set E) ∈ ae μ
      rw [← hs]
      exact Measure.support_mem_ae
    exact hh.mono fun x h => congrArg X.subtype (hi ⟨x,h⟩)
  have hg := gaussian_linear (μ := μ) r
  refine ⟨μ.map r, ⟨hg,?_,IsGaussian.integrable_id,?_,he⟩,?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    rw [← hi x]
    exact mem_support_map hc hc.measurable (by rw [hs]; exact x.property)
  · have hmean := gaussian_linear_mean (μ := μ.map r) X.subtype
    rwa [he] at hmean
  · rintro ν ⟨_,_,_,_,hν⟩
    rw [← hν, Measure.map_map hc.measurable hx.measurable,
      show (r ∘ X.subtype) = id from funext hi, Measure.map_id]

theorem center_gaussian [IsGaussian μ] (h : μ.support = Set.univ) :
    let ν := μ.map fun x => x - (∫ y, y ∂μ)
    IsGaussian ν ∧ ν.support = Set.univ ∧ (∫ x, x ∂ν) = 0 := by
  let m := ∫ y, y ∂μ
  have hc : Continuous fun x => x - m := continuous_id.sub continuous_const
  refine ⟨inferInstance,support_map_surjective hc hc.measurable
    (fun x => ⟨x + m,add_sub_cancel_right _ _⟩) h,?_⟩
  rw [integral_map (f := fun x => x) hc.measurable.aemeasurable measurable_id.aestronglyMeasurable]
  change (∫ x, id x - m ∂μ) = 0
  rw [integral_sub IsGaussian.integrable_id (integrable_const m)]
  simp [m]

end

theorem ambientSupport : Plan.ambientSupport := by
  intro M h
  let := h.1
  have hg := gaussian_linear (μ := M.μ) M.X.subtype
  refine ⟨hg,?_,IsGaussian.integrable_id,gaussian_linear_centered h.2.2.2.1 M.X.subtype⟩
  rw [support_linear M.X.subtype h.2.1, Submodule.range_subtype]

end ThreeSensors
