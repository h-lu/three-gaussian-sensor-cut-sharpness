module

public import Solution.Density

/-! A common submeasure of arbitrarily high mass for all sufficiently small
translations. Domination is exact and holds for nonnegative unbounded losses. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace ThreeSensors.Gaussian

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

theorem shift_restrict {ν : Measure E} [ν.IsAddRightInvariant] {f : E → ℝ} (hf : Continuous f)
    {S : Set E} (hS : MeasurableSet S) {r : ℝ} (hr : 0 ≤ r)
    {y : E} (hy : ∀ x ∈ S, r * f x ≤ f (x + y)) :
    let μ := ν.withDensity (fun x => ENNReal.ofReal (f x))
    (ENNReal.ofReal r • μ.restrict S).map (fun x => x + y) ≤ μ := by
  let F (x : E) := ENNReal.ofReal (f x)
  have hm : Measurable F := hf.measurable.ennreal_ofReal
  have hT : Measurable (fun x : E => x + y) := by fun_prop
  have hd : ENNReal.ofReal r • (ν.withDensity F).restrict S ≤
      ν.withDensity (fun x => F (x + y)) := by
    rw [restrict_withDensity hS,← withDensity_indicator hS,← withDensity_smul _
      (hm.indicator hS)]
    apply withDensity_mono
    refine .of_forall fun x => ?_
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact (ENNReal.ofReal_mul hr).symm.trans_le (ENNReal.ofReal_le_ofReal (hy x hx))
    · simp [hx]
  exact (Measure.map_mono hd hT).trans_eq (by rw [density_map _ hT hm,
    (measurePreserving_add_right ν y).map_eq])

theorem common_mass {μ : Measure E} [IsProbabilityMeasure μ] {f : E → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) {r : ℝ} (hr : r < 1) :
    ∃ (S : Set E) (δ : ℝ), MeasurableSet S ∧ 0 < δ ∧ r < μ.real S ∧
      ∀ y : E, ‖y‖ ≤ δ → ∀ x ∈ S, r * f x ≤ f (x+y) := by
  let S (n : ℕ) := {x : E | ∀ y : E, ‖y‖ ≤ 1 / ((n : ℝ)+1) → r * f x ≤ f (x+y)}
  have hcl (n : ℕ) : IsClosed (S n) := by
    simp only [S,Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.mul hf) (hf.comp (continuous_id'.add continuous_const))
  have hm : Monotone S := by
    intro n m h x hx y hy
    exact hx y (hy.trans (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr h) _)))
  have he : ⋃ n, S n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hlt : r * f x < f (x+0) := by
      simpa using mul_lt_mul_of_pos_right hr (hpos x)
    have ht : ContinuousAt (fun y => f (x+y)) 0 :=
      (hf.comp (continuous_const.add continuous_id')).continuousAt
    obtain ⟨ε,hε,h'⟩ := Metric.eventually_nhds_iff.mp (ht.eventually_const_lt hlt)
    obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε).exists
    exact Set.mem_iUnion.mpr ⟨n,fun y hy => (h' (by rw [dist_zero_right]; exact hy.trans_lt hn)).le⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [he,measure_univ] at ht
  have ht' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp ht
  rw [ENNReal.toReal_one] at ht'
  obtain ⟨n,hn⟩ := (ht'.eventually_const_lt hr).exists
  exact ⟨S n,1/((n : ℝ)+1),(hcl n).measurableSet,by positivity,hn,fun y hy x hx => hx y hy⟩

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {μ : Measure E} [IsGaussian μ]

theorem common_submeasure (hs : μ.support = Set.univ) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ (ρ : Measure E) (δ : ℝ), 0 < δ ∧ 1 - ε ≤ ρ.real Set.univ ∧
      ∀ y : E, ‖y‖ ≤ δ → ρ.map (fun x => x + y) ≤ μ := by
  obtain ⟨ν,f,hν,hf,hp,he⟩ := positive_density hs
  let r := 1 - ε/2
  have hr : 0 ≤ r := by unfold r; linarith
  obtain ⟨S,δ,hS,hδ,hm,h⟩ := common_mass (μ := μ) hf hp (r := r) (by unfold r; linarith)
  refine ⟨ENNReal.ofReal r • μ.restrict S,δ,hδ,?_,fun y hy => ?_⟩
  · simp only [Measure.real,smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hr]
    have hle := mul_le_mul_of_nonneg_left hm.le hr
    exact le_trans (by unfold r; nlinarith [sq_nonneg ε]) hle
  · rw [he]
    exact shift_restrict hf hS hr (h y hy)

end ThreeSensors.Gaussian

namespace ThreeSensors.Model

def move (M : Model) (y : M.X) (ω : M.Trial) : M.Trial := (ω.1 + y,ω.2)

@[fun_prop] theorem measurable_move (M : Model) (y : M.X) : Measurable (M.move y) :=
  (measurable_fst.add measurable_const).prodMk measurable_snd

@[simp] theorem move_zero (M : Model) : M.move 0 = id := by
  funext ω
  simp [move]

theorem move_add (M : Model) (y z : M.X) : M.move (y+z) = M.move z ∘ M.move y := by
  funext ω
  simp [move,add_assoc]

/-- A single submeasure works across all policies and shifts in this ball. -/
structure Centers (M : Model) (ε : ℝ) where
  ρ : Measure M.Trial
  δ : ℝ
  pos : 0 < δ
  mass : 1 - ε ≤ ρ.real Set.univ
  move_le : ∀ y, ‖y‖ ≤ δ → ρ.map (M.move y) ≤ M.law

variable {M : Model} {ε b : ℝ} {c : M.Policy}
theorem Valid.centers (h : M.Valid) (hε : 0 < ε) (hε' : ε ≤ 1) : Nonempty (M.Centers ε) := by
  let := h.1
  obtain ⟨ρ,δ,hδ,hm,he⟩ := Gaussian.common_submeasure h.2.1 hε hε'
  refine ⟨ρ.prod seedLaw,δ,hδ,?_,fun y hy => ?_⟩
  · rw [measureReal_def,← Set.univ_prod_univ,Measure.prod_prod,measure_univ (μ := seedLaw),mul_one]
    exact hm
  · have ht := Measure.map_prod_map ρ seedLaw (measurable_id'.add (measurable_const (a := y)))
      measurable_id
    rw [Measure.map_id] at ht
    exact ht.symm.trans_le (Measure.prod_mono (he y hy) le_rfl)

namespace Centers
variable (P : M.Centers ε) {y : M.X}

theorem le_law : P.ρ ≤ M.law := by
  simpa using P.move_le 0 (by simpa using P.pos.le)

instance [IsProbabilityMeasure M.μ] : IsFiniteMeasure P.ρ :=
  isFiniteMeasure_of_le _ P.le_law

theorem integral_move {f : M.Trial → ℝ} (hy : ‖y‖ ≤ P.δ) (hf : Integrable f M.law)
    (hn : ∀ ω, 0 ≤ f ω) :
    Integrable (fun ω => f (M.move y ω)) P.ρ ∧
    (∫ ω, f (M.move y ω) ∂P.ρ) ≤ ∫ ω, f ω ∂M.law := by
  have hi := hf.mono_measure (P.move_le y hy)
  have hm := M.measurable_move y
  exact ⟨hi.comp_measurable hm,
    (integral_map hm.aemeasurable hi.aestronglyMeasurable).symm.trans_le
      (integral_mono_measure (P.move_le _ hy) (.of_forall hn) hf)⟩

theorem lengths_move (hy : ‖y‖ ≤ P.δ) (hc : M.FiniteLengths c) (i : Sensor) :
    Integrable (fun ω => M.bits c i (M.move y ω)) P.ρ ∧
    (∫ ω, M.bits c i (M.move y ω) ∂P.ρ) ≤ M.lengths c i :=
  P.integral_move hy (hc i) (fun ω => zero_le_one.trans (M.bits_ge_one c i ω))

theorem mse_move (hy : ‖y‖ ≤ P.δ) (hc : M.MSE b c) :
    Integrable (fun ω => M.error c (M.move y ω) ^ 2) P.ρ ∧
    (∫ ω, M.error c (M.move y ω) ^ 2 ∂P.ρ) ≤ (2 : ℝ) ^ (-2*b) :=
  (P.integral_move hy hc.1 (fun _ => sq_nonneg _)).imp_right (fun he => he.trans hc.2)

theorem almostSure_move (hy : ‖y‖ ≤ P.δ) (hc : M.AlmostSure b c) :
    ∀ᵐ ω ∂P.ρ, M.error c (M.move y ω) ≤ (2 : ℝ) ^ (-b) :=
  (ae_map_iff (M.measurable_move y).aemeasurable
    (measurableSet_le (M.measurable_error c) measurable_const)).mp
      (hc.filter_mono (ae_mono (P.move_le _ hy)))

theorem bounded_integral [IsProbabilityMeasure M.μ] {f : M.Trial → ℝ} {B : ℝ}
    (hf : Measurable f) (hB : 0 ≤ B) (hn : ∀ ω, 0 ≤ f ω) (hu : ∀ ω, f ω ≤ B) :
    (∫ ω, f ω ∂M.law) ≤ (∫ ω, f ω ∂P.ρ) + ε * B := by
  have hi : Integrable f M.law := (integrable_const B).mono' hf.aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hn ω)]; exact hu ω)
  have he := integral_mono_measure P.le_law
    (.of_forall fun ω => sub_nonneg.mpr (hu ω)) ((integrable_const B).sub hi)
  rw [integral_sub (integrable_const _) (hi.mono_measure P.le_law),
    integral_sub (integrable_const _) hi,integral_const,integral_const,smul_eq_mul,smul_eq_mul]
    at he
  have h1 : M.law.real Set.univ = 1 := by simp
  rw [h1] at he
  linarith [mul_le_mul_of_nonneg_right P.mass hB]

end Centers
end ThreeSensors.Model
