module

public import Solution.Sequence
public import Solution.Cuts

/-! The cost lower limit is realized along policies to leading order.
Only positively priced components have to be bounded along this sequence. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Asymptotics
open scoped ENNReal Topology

namespace ThreeSensors.Model
variable {M : Model} {p a : Triple}

theorem Valid.cost_run (h : M.Valid) (hp : 0 ≤ p) :
    ∃ r : M.Run M.MSE, Tendsto (fun n => cost p (r.rate n)) atTop (𝓝 (M.lowerCost p).toReal) := by
  obtain ⟨b',hb',ht⟩ := exists_seq_tendsto_liminf (u := M.normalizedCost p) (f := atTop)
  let b (n : ℕ) := max (b' n) 1
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono (fun _ => le_max_left _ _) ht
  have hpos : ∀ n, 0 < b n := fun _ => lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hr : Tendsto (fun n => M.realRate p (b n)) atTop (𝓝 (M.lowerCost p).toReal) := by
    have hlim := (ENNReal.tendsto_toReal (h.lowerCost_lt_top hp).ne).comp hb'
    refine hlim.congr' ?_
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    simp only [Function.comp_apply,b,max_eq_left hn.le]
    exact h.normalizedCost_toReal hp (zero_lt_one.trans hn)
  choose c hf hm hc using fun n => h.near_optimal p (b n) zero_lt_one
  let r : M.Run M.MSE := ⟨b,c,hpos,hb,hf,hm⟩
  have hu : Tendsto (fun n => M.realRate p (b n) + 1 / b n)
      atTop (𝓝 (M.lowerCost p).toReal) := by
    simpa using hr.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hb)
  refine ⟨r,tendsto_of_tendsto_of_tendsto_of_le_of_le hr hu (fun n => ?_) (fun n => ?_)⟩
  · unfold Run.rate
    rw [cost_div]
    exact div_le_div_of_nonneg_right (realCost_le hp (hf n) (hm n)) (hpos n).le
  · unfold Run.rate
    rw [cost_div,realRate,← add_div]
    exact div_le_div_of_nonneg_right (hc n).le (hpos n).le

theorem Valid.price_limits (h : M.Valid) (hp : 0 ≤ p) :
    ∃ (r : M.Run M.MSE) (a : Triple), 0 ≤ a ∧
      (∀ i, 0 < p i → Tendsto (fun n => r.rate n i) atTop (𝓝 (a i))) ∧
      cost p a = (M.lowerCost p).toReal := by
  obtain ⟨r,hr⟩ := h.cost_run hp
  let v (n : ℕ) (i : Sensor) := p i * r.rate n i
  let R := (M.lowerCost p).toReal + 1
  have hv (n : ℕ) : 0 ≤ v n := fun i => mul_nonneg (hp i) (r.nonneg n i)
  have hb : ∀ᶠ n in atTop, v n ∈ Set.Icc 0 (fun _ => R) := by
    filter_upwards [hr.eventually_le_const (lt_add_one _)] with n hn
    exact ⟨hv n,fun i => (Finset.single_le_sum (f := v n)
      (fun j _ => hv n j) (Finset.mem_univ i)).trans hn⟩
  obtain ⟨w,hw,φ,hφ,hw'⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  let a (i : Sensor) := w i / p i
  have he (i : Sensor) : p i * a i = w i := by
    rcases (hp i).eq_or_lt with hi | hi
    · have h' := tendsto_pi_nhds.mp hw' i
      have h0 : p i = 0 := hi.symm
      simp only [Function.comp_apply,v,h0,zero_mul] at h'
      rw [h0,zero_mul]
      exact tendsto_nhds_unique tendsto_const_nhds h'
    · exact mul_div_cancel₀ _ hi.ne'
  refine ⟨r.subseq φ hφ.tendsto_atTop,a,fun i => div_nonneg (hw.1 i) (hp i),?_,?_⟩
  · intro i hi
    have h' := (tendsto_pi_nhds.mp hw' i).div_const (p i)
    exact h'.congr' (.of_forall fun n => mul_div_cancel_left₀ _ hi.ne')
  · have hs : Continuous (fun x : Triple => ∑ i, x i) := by fun_prop
    have ht := (hs.tendsto w).comp hw'
    unfold cost
    simp only [he]
    exact tendsto_nhds_unique ht (hr.comp hφ.tendsto_atTop)

theorem Valid.price_positive (h : M.Valid) (hp : ∀ i, 0 < p i) :
    ∃ a ∈ M.sequential M.MSE, cost p a = (M.lowerCost p).toReal := by
  obtain ⟨r,a,_,ht,he⟩ := h.price_limits (p := p) (fun i => (hp i).le)
  exact ⟨a,r.sequential (fun i => r.upper_of_tendsto (ht i (hp i))),he⟩

theorem Valid.normalized_eventually_lt (h : M.Valid) (hp : 0 ≤ p) (ha : a ∈ M.full M.MSE)
    {r : ℝ≥0∞} (hr : ENNReal.ofReal (cost p a) < r) :
    ∀ᶠ b in atTop, M.normalizedCost p b < r := by
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal t) (𝓝[>] cost p a)
      (𝓝 (ENNReal.ofReal (cost p a))) :=
    ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] cost p a, cost p a < t := self_mem_nhdsWithin
  obtain ⟨t,he,he'⟩ := (hpos.and (ht.eventually_lt_const hr)).exists
  filter_upwards [full.realRate_eventually_lt hp ha he,eventually_gt_atTop 0] with b hb hb'
  rw [h.normalizedCost_eq _ hb']
  exact (ENNReal.ofReal_le_ofReal hb.le).trans_lt he'

theorem Valid.lowerCost_le (h : M.Valid) (hp : 0 ≤ p) (ha : a ∈ M.full M.MSE) :
    M.lowerCost p ≤ ENNReal.ofReal (cost p a) := by
  by_contra! hlt
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  exact hr'.not_ge (liminf_le_of_frequently_le
    ((h.normalized_eventually_lt hp ha hr).mono fun _ he => he.le).frequently)

theorem Valid.price_limit (h : M.Valid) (hp : 0 ≤ p) (ha : a ∈ M.full M.MSE)
    (hl : ENNReal.ofReal (cost p a) ≤ M.lowerCost p) :
    Tendsto (M.normalizedCost p) atTop (𝓝 (ENNReal.ofReal (cost p a))) :=
  tendsto_order.mpr ⟨fun _ hr => eventually_lt_of_lt_liminf (hr.trans_le hl),
    fun _ hr => h.normalized_eventually_lt hp ha hr⟩

end ThreeSensors.Model
