module

public import Foundations

/-! The seed experiment of (2.1) and the error tests of Definition 2.1. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Asymptotics
open scoped unitInterval ENNReal Topology
namespace ThreeSensors

instance probability_seedLaw : IsProbabilityMeasure seedLaw := by
  unfold seedLaw
  infer_instance

namespace Model
variable {M : Model} {c : M.Policy} {b : ℝ}

instance probability_law [IsProbabilityMeasure M.μ] : IsProbabilityMeasure M.law := by
  unfold law
  infer_instance

theorem Valid.prob (h : M.Valid) : IsProbabilityMeasure M.μ := by
  let := h.1
  infer_instance

theorem Valid.prob_law (h : M.Valid) : IsProbabilityMeasure M.law := by
  let := h.prob
  infer_instance

@[fun_prop] theorem measurable_reading (M : Model) (i : Sensor) : Measurable (M.reading i) :=
  (M.reading i).continuous_of_finiteDimensional.measurable

@[fun_prop] theorem measurable_F (M : Model) : Measurable M.F :=
  M.F.continuous_of_finiteDimensional.measurable

@[fun_prop] theorem measurable_messages (M : Model) (c : M.Policy) :
    Measurable (M.messages c) :=
  Measurable.of_eval fun i => (c.send_measurable i).comp
    (((M.measurable_reading i).comp measurable_fst).prodMk measurable_snd.fst.eval)

@[fun_prop] theorem measurable_bits (M : Model) (c : M.Policy) (i : Sensor) :
    Measurable (M.bits c i) :=
  (measurable_of_countable (fun w : Word => (w.length : ℝ))).comp
    ((M.measurable_messages c).eval (a := i))

@[fun_prop] theorem measurable_error (M : Model) (c : M.Policy) :
    Measurable (M.error c) :=
  ((c.decode_measurable.comp ((M.measurable_messages c).prodMk measurable_snd.snd)).sub
    (M.measurable_F.comp measurable_fst)).norm

theorem bits_ge_one (M : Model) (c : M.Policy) (i : Sensor) (ω : M.Trial) :
    1 ≤ M.bits c i ω := by
  have h : (M.messages c ω i) ≠ [] := by
    intro e
    apply c.nonemptyWords i
    rw [← e]
    exact c.send_mem i _
  unfold bits
  exact_mod_cast List.length_pos_of_ne_nil h

theorem lengths_nonneg (M : Model) (c : M.Policy) : 0 ≤ M.lengths c :=
  fun i => integral_nonneg fun ω => zero_le_one.trans (M.bits_ge_one c i ω)

theorem FiniteLengths.ge_one [IsProbabilityMeasure M.μ] (h : M.FiniteLengths c)
    (i : Sensor) : 1 ≤ M.lengths c i := by
  simpa [lengths] using integral_mono (integrable_const (μ := M.law) (1 : ℝ)) (h i)
    (fun ω => M.bits_ge_one c i ω)

theorem Uniform.almostSure (h : M.Uniform b c) : M.AlmostSure b c :=
  Filter.Eventually.of_forall fun ω => h.2 ω.1 ω.2

theorem AlmostSure.mse [IsProbabilityMeasure M.μ] (h : M.AlmostSure b c) : M.MSE b c := by
  have he : ((2 : ℝ) ^ (-b)) ^ 2 = 2 ^ (-2 * b) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num [neg_mul, mul_comm]
  have hb : ∀ᵐ ω ∂M.law, M.error c ω ^ 2 ≤ (2 : ℝ) ^ (-2 * b) := by
    rw [← he]
    exact h.mono fun ω hω => pow_le_pow_left₀ (norm_nonneg _) hω 2
  have hc := integrable_const (μ := M.law) ((2 : ℝ) ^ (-2 * b))
  have hi := hc.mono' ((M.measurable_error c).pow_const (2 : ℕ)).aestronglyMeasurable
    (hb.mono fun ω hω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (M.error c ω))]; exact hω)
  exact ⟨hi, by simpa using integral_mono_ae hi hc hb⟩

theorem Uniform.mse [IsProbabilityMeasure M.μ] (h : M.Uniform b c) : M.MSE b c :=
  h.almostSure.mse

theorem MSE.mono {b' : ℝ} (h : M.MSE b c) (hle : b' ≤ b) : M.MSE b' c :=
  ⟨h.1, h.2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonpos_left hle (by norm_num)))⟩

theorem Uniform.mono {b' : ℝ} (h : M.Uniform b c) (hle : b' ≤ b) : M.Uniform b' c :=
  ⟨h.1, fun x u => (h.2 x u).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (neg_le_neg hle))⟩

end Model

theorem measurableExperiment : Plan.measurableExperiment :=
  fun M h => ⟨h.prob_law,fun c => ⟨M.measurable_messages c,M.measurable_error c,
    M.measurable_bits c⟩⟩

end ThreeSensors
