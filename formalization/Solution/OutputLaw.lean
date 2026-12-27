module

public import Solution.Channels

/-! Integrating the conditional representation. All length and error tests below
refer to the joint law with the original, unrounded input. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

namespace ThreeSensors
open Plan

variable {M N : Model}

abbrev Output (M : Model) := (Sensor → Word) × Vec M.s

def Model.out (M : Model) (c : M.Policy) (ω : M.Trial) : Output M :=
  (M.messages c ω, c.decode (M.messages c ω, ω.2.2))

@[fun_prop] theorem Model.measurable_out (M : Model) (c : M.Policy) : Measurable (M.out c) :=
  (M.measurable_messages c).prodMk
    (c.decode_measurable.comp ((M.measurable_messages c).prodMk measurable_snd.snd))

namespace Plan.Channels

def experiment (k : Channels M) : Kernel M.X (Output M) where
  toFun x := (Measure.pi fun i => k.encoder i (M.reading i x)).compProd k.decoder
  measurable' := by
    obtain ⟨c,hc⟩ := (ThreeSensors.seedRepresentation M).2 k
    have he : (fun x => (Measure.pi fun i => k.encoder i (M.reading i x)).compProd k.decoder) =
        (samplingKernel _ (M.measurable_out c) seedLaw : M.X → Measure (Output M)) :=
      funext fun x => (hc.2 x).symm
    rw [he]
    exact Kernel.measurable _

instance (k : Channels M) : IsMarkovKernel k.experiment := by
  let := k.stochastic
  let := k.stochasticDecoder
  refine ⟨fun x => ?_⟩
  change IsProbabilityMeasure ((Measure.pi fun i => k.encoder i (M.reading i x)).compProd k.decoder)
  infer_instance

def jointLaw (k : Channels M) : Measure (M.X × Output M) := M.μ.compProd k.experiment

end Plan.Channels

namespace Plan.SameExperiment
variable {c : M.Policy} {k : Channels M}

theorem joint [SFinite M.μ] (h : SameExperiment c k) :
    M.law.map (fun ω => (ω.1, M.out c ω)) = k.jointLaw := by
  have he : ∀ x, seedLaw.map (fun u => M.out c (x,u)) = k.experiment x := h.2
  have hs : SFinite (M.μ.map id) := by rw [Measure.map_id]; infer_instance
  have hm := map_pair_sample M.μ seedLaw measurable_id (M.measurable_out c) k.experiment he
  rw [Measure.map_id] at hm
  exact hm

theorem map_stat [SFinite M.μ] (h : SameExperiment c k) {Z : Type*} [MeasurableSpace Z]
    {f : M.X × Output M → Z} (hf : Measurable f) :
    k.jointLaw.map f = M.law.map (fun ω => f (ω.1,M.out c ω)) := by
  rw [← h.joint]
  exact Measure.map_map hf (measurable_fst.prodMk (M.measurable_out c))

theorem map_error [SFinite M.μ] (h : SameExperiment c k) :
    k.jointLaw.map (fun t => ‖t.2.2 - M.F t.1‖) = M.law.map (M.error c) :=
  h.map_stat ((measurable_snd.snd.sub (M.measurable_F.comp measurable_fst)).norm)

theorem map_bits [SFinite M.μ] (h : SameExperiment c k) (i : Sensor) :
    k.jointLaw.map (fun t => ((t.2.1 i).length : ℝ)) = M.law.map (M.bits c i) :=
  h.map_stat ((measurable_of_countable (fun w : Word => (w.length : ℝ))).comp
    (measurable_snd.fst.eval (a := i)))

end Plan.SameExperiment

namespace Model
variable {c : M.Policy} {d : N.Policy}

/-- Transfer both integrability and the integral, even when a test is infeasible. -/
theorem moments_of_map_eq {X X' Y : Type*}
    [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure X'} {f : X → Y} {g : X' → Y}
    (hf : Measurable f) (hg : Measurable g) (h : μ.map f = ν.map g)
    {u : Y → ℝ} (hu : Measurable u) :
    (Integrable (u ∘ f) μ ↔ Integrable (u ∘ g) ν) ∧
      (∫ x, u (f x) ∂μ) = ∫ x, u (g x) ∂ν := by
  constructor
  · rw [← integrable_map_measure hu.aestronglyMeasurable hf.aemeasurable,
      ← integrable_map_measure hu.aestronglyMeasurable hg.aemeasurable,h]
  · rw [← integral_map hf.aemeasurable hu.aestronglyMeasurable,
      ← integral_map hg.aemeasurable hu.aestronglyMeasurable,h]

theorem lengths_of_map_eq (h : ∀ i, M.law.map (M.bits c i) = N.law.map (N.bits d i)) :
    (M.FiniteLengths c ↔ N.FiniteLengths d) ∧ M.lengths c = N.lengths d := by
  have ht i := moments_of_map_eq (M.measurable_bits c i) (N.measurable_bits d i)
    (h i) measurable_id
  exact ⟨forall_congr' fun i => (ht i).1, funext fun i => (ht i).2⟩

theorem mse_of_map_eq (h : M.law.map (M.error c) = N.law.map (N.error d)) (b : ℝ) :
    M.MSE b c ↔ N.MSE b d := by
  obtain ⟨hi,he⟩ := moments_of_map_eq (M.measurable_error c) (N.measurable_error d)
    h (measurable_id.pow_const (2 : ℕ))
  exact and_congr hi (iff_of_eq (congrArg (· ≤ (2 : ℝ) ^ (-2 * b)) he))

theorem almostSure_of_map_eq (h : M.law.map (M.error c) = N.law.map (N.error d)) (b : ℝ) :
    M.AlmostSure b c ↔ N.AlmostSure b d := by
  have hs : MeasurableSet {y : ℝ | y ≤ 2 ^ (-b)} := measurableSet_Iic
  exact (ae_map_iff (M.measurable_error c).aemeasurable hs).symm.trans
    (by rw [h]; exact ae_map_iff (N.measurable_error d).aemeasurable hs)

end Model

theorem Plan.SameExperiment.transfer [SFinite M.μ] {c d : M.Policy} {k : Channels M}
    (hc : SameExperiment c k) (hd : SameExperiment d k) :
    (M.FiniteLengths c ↔ M.FiniteLengths d) ∧ M.lengths c = M.lengths d ∧
      (∀ b, M.MSE b c ↔ M.MSE b d) ∧ (∀ b, M.AlmostSure b c ↔ M.AlmostSure b d) := by
  have he := hc.map_error.symm.trans hd.map_error
  obtain ⟨hf,hl⟩ := Model.lengths_of_map_eq (c := c) (d := d)
    (fun i => (hc.map_bits i).symm.trans (hd.map_bits i))
  exact ⟨hf,hl,Model.mse_of_map_eq he,Model.almostSure_of_map_eq he⟩

end ThreeSensors
