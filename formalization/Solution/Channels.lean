module

public import Solution.Experiment

/-! Exact representation of the product experiment at each supported input.
The repair in the converse is made in the full product space, with sections of
measure zero for each reading. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

namespace ThreeSensors
open Plan

section
variable {X Y U : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace U]

/-- Distribution of a measurable sampler as a kernel in its first argument. -/
def samplingKernel (f : X × U → Y) (hf : Measurable f) (ν : Measure U) [SFinite ν] :
    Kernel X Y where
  toFun x := ν.map (fun u => f (x,u))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    have h (x : X) : Measurable fun u => f (x,u) := hf.comp measurable_prodMk_left
    simp only [Measure.map_apply (h _) hs]
    exact measurable_measure_prodMk_left (ν := ν) (hf hs)

theorem samplingKernel_apply {f : X × U → Y} (hf : Measurable f) (ν : Measure U)
    [SFinite ν] (x : X) :
    samplingKernel f hf ν x = ν.map (fun u => f (x,u)) := rfl

instance {f : X × U → Y} (hf : Measurable f) (ν : Measure U) [IsProbabilityMeasure ν] :
    IsMarkovKernel (samplingKernel f hf ν) := by
  refine ⟨fun x => ⟨?_⟩⟩
  rw [samplingKernel_apply, Measure.map_apply
    (show Measurable fun u => f (x,u) from hf.comp measurable_prodMk_left)
    MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-- Drawing an independent seed after observing a random variable realizes the
joint law of that variable and the subsequent stochastic kernel. -/
theorem map_pair_sample {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ν : Measure U) [SFinite ν] {g : Ω → X} (hg : Measurable g)
    [SFinite (μ.map g)] {f : X × U → Y} (hf : Measurable f)
    (κ : Kernel X Y) [IsSFiniteKernel κ]
    (hk : ∀ x, ν.map (fun u => f (x,u)) = κ x) :
    (μ.prod ν).map (fun t => (g t.1, f (g t.1,t.2))) = (μ.map g).compProd κ := by
  have h : Measurable fun t : Ω × U => (g t.1, f (g t.1,t.2)) :=
    (hg.comp measurable_fst).prodMk
    (hf.comp ((hg.comp measurable_fst).prodMk (measurable_snd (α := Ω) (β := U))))
  ext s hs
  rw [Measure.map_apply h hs, Measure.prod_apply (h hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hg]
  apply lintegral_congr
  intro w
  rw [← hk, Measure.map_apply
    (show Measurable fun u => f (g w,u) from hf.comp measurable_prodMk_left)
    (measurable_prodMk_left hs)]
  rfl

/-- A seed implementation with no illegal values, even on exceptional seeds. -/
theorem supported_sampler [Nonempty X] [Nonempty Y] [StandardBorelSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ] (A : Set Y) (hA : MeasurableSet A)
    (hs : ∀ x, κ x A = 1) :
    ∃ f : X × I → Y, Measurable f ∧ (∀ z, f z ∈ A) ∧
        ∀ x, volume.map (fun u => f (x,u)) = κ x := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have hne : A.Nonempty := by
    by_contra! hn
    have hz := hs x₀
    simp [hn] at hz
  obtain ⟨y,hy⟩ := hne
  obtain ⟨g,hg,heg⟩ := κ.exists_measurable_map_eq_unitInterval
  let fix : Y → Y := fun v => if v ∈ A then v else y
  have hm : Measurable fix := Measurable.ite hA measurable_id measurable_const
  refine ⟨fix ∘ Function.uncurry g, hm.comp hg, ?_, fun x => ?_⟩
  · intro z
    simp only [Function.comp_apply, fix]
    split <;> assumption
  · have ha : ∀ᵐ u ∂(volume : Measure I), g x u ∈ A := by
      rw [ae_iff]
      apply (prob_compl_eq_zero_iff (hA.preimage (hg.of_uncurry_left (x := x)))).mpr
      rw [← Measure.map_apply hg.of_uncurry_left hA, heg, hs]
    rw [← heg x]
    exact Measure.map_congr (ha.mono fun u hu => ite_eq_left hu)

end

namespace Model.Policy
variable {M : Model} (c : M.Policy)

/-- Four kernels obtained directly from the four local seeds. -/
def channels : Channels M where
  alphabet := c.alphabet
  prefixFree := c.prefixFree
  nonemptyWords := c.nonemptyWords
  encoder i := samplingKernel _ (c.send_measurable i) volume
  stochastic := fun _ => inferInstance
  supported := by
    intro i x
    rw [samplingKernel_apply, Measure.map_apply
      (show Measurable fun u => c.send i (x,u) from
        (c.send_measurable i).comp measurable_prodMk_left)
      (show MeasurableSet (c.alphabet i) from trivial)]
    have he : (fun u => c.send i (x,u)) ⁻¹' c.alphabet i = Set.univ :=
      Set.eq_univ_of_forall fun u => c.send_mem i (x,u)
    rw [he,measure_univ]
  decoder := samplingKernel _ c.decode_measurable volume
  stochasticDecoder := inferInstance

theorem sameExperiment_of_sections (k : Channels M) (ha : c.alphabet = k.alphabet)
    (hs : ∀ i x, volume.map (fun u => c.send i (x,u)) = k.encoder i x)
    (hd : ∀ w, volume.map (fun u => c.decode (w,u)) = k.decoder w) :
    SameExperiment c k := by
  refine ⟨ha, fun x => ?_⟩
  let v : Sensor → Measure I := fun _ => volume
  let f := fun (i : Sensor) u => c.send i (M.reading i x,u)
  let g := fun (u : Sensor → I) i => f i (u i)
  have hf (i : Sensor) : Measurable (f i) :=
    (c.send_measurable i).comp measurable_prodMk_left
  have hg : Measurable g := Measurable.of_eval fun i => (hf i).comp (measurable_pi_apply i)
  have hμ (i : Sensor) : IsProbabilityMeasure ((v i).map (f i)) := by
    let := k.stochastic i
    change IsProbabilityMeasure (volume.map (fun u => c.send i (M.reading i x,u)))
    rw [hs]
    infer_instance
  have he : (Measure.pi v).map g = Measure.pi fun i => k.encoder i (M.reading i x) := by
    refine (Measure.pi_map_pi (μ := v) (f := f) (fun i => (hf i).aemeasurable)).trans ?_
    exact congrArg Measure.pi (funext fun i => hs i (M.reading i x))
  let := k.stochasticDecoder
  rw [← he]
  exact map_pair_sample (Measure.pi v) volume hg c.decode_measurable k.decoder hd

theorem sameExperiment : SameExperiment c c.channels :=
  c.sameExperiment_of_sections _ rfl (fun _ _ => rfl) (fun _ => rfl)

end Model.Policy

theorem seedRepresentation : Plan.seedRepresentation := by
  intro M
  refine ⟨fun c => ⟨c.channels,c.sameExperiment⟩, fun k => ?_⟩
  have h (i : Sensor) := by
    let := k.stochastic i
    exact supported_sampler (k.encoder i) (k.alphabet i) (by trivial) (k.supported i)
  choose send hsend hmem he using h
  let := k.stochasticDecoder
  obtain ⟨decode,hd,hde⟩ := k.decoder.exists_measurable_map_eq_unitInterval
  let c : M.Policy := ⟨k.alphabet, k.prefixFree, k.nonemptyWords, send, hsend,
    hmem, Function.uncurry decode, hd⟩
  exact ⟨c,c.sameExperiment_of_sections k rfl he hde⟩

end ThreeSensors
