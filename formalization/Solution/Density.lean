module

public import Solution.Gaussian
public import Mathlib.MeasureTheory.Integral.Pi

/-! A strictly positive continuous density relative to an invariant measure on
the support itself. The Gaussian can be singular in the ambient readings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Module
open scoped NNReal ENNReal

namespace ThreeSensors.Gaussian

theorem density_map {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] (ν : Measure E)
    {T : E → F} {f : F → ℝ≥0∞} (hT : Measurable T) (hf : Measurable f) :
    (ν.withDensity (fun x => f (T x))).map T = (ν.map T).withDensity f := by
  ext S hS
  rw [Measure.map_apply hT hS,withDensity_apply _ (hT hS),withDensity_apply _ hS,
    setLIntegral_map hS hf hT]

theorem product_density {ι : Type*} [Fintype ι] (c : ι → ℝ) (v : ι → ℝ≥0)
    (hv : ∀ i, v i ≠ 0) :
    (Measure.pi fun i => gaussianReal (c i) (v i)) =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal (c i) (v i) (x i))) := by
  apply Measure.pi_eq
  intro S hS
  let f i := gaussianPDFReal (c i) (v i)
  have hn (i : ι) (x : ℝ) : 0 ≤ f i x := gaussianPDFReal_nonneg _ _ _
  have hi (i : ι) : Integrable (f i) (volume.restrict (S i)) :=
    (integrable_gaussianPDFReal _ _).restrict
  have h' (i : ι) : 0 ≤ ∫ x in S i, f i x := integral_nonneg (hn i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hS),volume_pi,Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi) (.of_forall fun x =>
      Finset.prod_nonneg fun i _ => hn i (x i)),integral_fintype_prod_eq_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => h' i)]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral _ (hv i) _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsGaussian μ]

theorem positive_density (hs : μ.support = Set.univ) :
    ∃ (ν : Measure E) (f : E → ℝ), ν.IsAddRightInvariant ∧ Continuous f ∧
      (∀ x, 0 < f x) ∧ μ = ν.withDensity (fun x => ENNReal.ofReal (f x)) := by
  obtain ⟨n,e,c,v,hv,he⟩ := diagonal hs
  let vol := (volume : Measure (Fin n → ℝ))
  let ν := vol.map e.symm
  let f (x : E) := ∏ i, gaussianPDFReal (c i) (v i) (e x i)
  have hf : Continuous f := by
    have hc : Continuous e := e.continuous_of_finiteDimensional
    simp only [f,gaussianPDFReal_def]
    fun_prop
  have hm : Measurable e := e.continuous_of_finiteDimensional.measurable
  have hm' : Measurable e.symm := e.symm.continuous_of_finiteDimensional.measurable
  refine ⟨ν,f,⟨fun y => ?_⟩,hf,
    fun x => Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (hv i),?_⟩
  · unfold ν
    have he' : (fun x : E => x + y) ∘ e.symm = e.symm ∘ (fun z => z + e y) := by
      ext1
      simp
    rw [Measure.map_map (by fun_prop) hm',he',← Measure.map_map hm' (by fun_prop),
      (measurePreserving_add_right vol _).map_eq]
  · unfold ν
    rw [← density_map _ hm' hf.measurable.ennreal_ofReal]
    have h : (μ.map e).map e.symm = μ := by
      rw [Measure.map_map hm' hm]
      simp [Function.comp_def]
    refine h.symm.trans ?_
    rw [he,product_density c v hv]
    simp [f,vol]

end ThreeSensors.Gaussian
