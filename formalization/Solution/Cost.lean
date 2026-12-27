module

public import Solution.Quantizer

/-! Real infima, extended prices and choices of nearly optimal policies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped ENNReal Topology

namespace ThreeSensors
variable {p a a' : Triple}

theorem cost_nonneg (hp : 0 ≤ p) (ha : 0 ≤ a) : 0 ≤ cost p a :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (ha i)

theorem cost_mono (hp : 0 ≤ p) (ha : a ≤ a') : cost p a ≤ cost p a' :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hp i)

theorem cost_add (p a a' : Triple) : cost p (a + a') = cost p a + cost p a' := by
  simp [cost,mul_add,Finset.sum_add_distrib]

theorem cost_smul (p a : Triple) (b : ℝ) : cost p (b • a) = b * cost p a := by
  simp [cost,Finset.mul_sum,mul_left_comm]

theorem cost_div (p a : Triple) (b : ℝ) :
    cost p (fun i => a i / b) = cost p a / b := by
  simp [cost,Finset.sum_div,mul_div_assoc]

@[fun_prop] theorem continuous_cost (p : Triple) : Continuous (cost p) := by
  unfold cost
  fun_prop

namespace Model
open Plan
variable {M : Model} {c : M.Policy} {b : ℝ}

def costSet (M : Model) (p : Triple) (b : ℝ) : Set ℝ :=
  {t | ∃ c : M.Policy, M.FiniteLengths c ∧ M.MSE b c ∧ cost p (M.lengths c) = t}

theorem costSet_nonneg (hp : 0 ≤ p) {r : ℝ} (hr : r ∈ M.costSet p b) : 0 ≤ r := by
  obtain ⟨c,_,_,rfl⟩ := hr
  exact cost_nonneg hp (M.lengths_nonneg c)

theorem Valid.costSet_nonempty (h : M.Valid) (p : Triple) (b : ℝ) :
    (M.costSet p b).Nonempty := by
  obtain ⟨c,hf,hm⟩ := h.mse_exists b
  exact ⟨_,c,hf,hm,rfl⟩

theorem Valid.realCost_nonneg (h : M.Valid) (hp : 0 ≤ p) (b : ℝ) : 0 ≤ realCost M p b :=
  le_csInf (h.costSet_nonempty p b) fun _ hr => costSet_nonneg hp hr

theorem realCost_le (hp : 0 ≤ p) (hf : M.FiniteLengths c) (hm : M.MSE b c) :
    realCost M p b ≤ cost p (M.lengths c) :=
  csInf_le (s := M.costSet p b) ⟨0,fun _ hr => costSet_nonneg hp hr⟩ ⟨c,hf,hm,rfl⟩

theorem Valid.near_optimal (h : M.Valid) (p : Triple) (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ c : M.Policy, M.FiniteLengths c ∧ M.MSE b c ∧
      cost p (M.lengths c) < realCost M p b + ε := by
  obtain ⟨_,⟨c,hf,hm,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (h.costSet_nonempty p b)
    (lt_add_of_pos_right _ he)
  exact ⟨c,hf,hm,hr⟩

theorem Valid.operationalCost_eq (h : M.Valid) (p : Triple) (b : ℝ) :
    M.operationalCost p b = ENNReal.ofReal (realCost M p b) := by
  let P (c : M.Policy) := M.FiniteLengths c ∧ M.MSE b c
  let r (c : Subtype P) := cost p (M.lengths c.val)
  have he : M.costSet p b = Set.range r := by
    ext t
    exact ⟨fun ⟨c,hf,hm,hr⟩ => ⟨⟨c,hf,hm⟩,hr⟩,fun ⟨c,hc⟩ =>
      ⟨c.val,c.property.1,c.property.2,hc⟩⟩
  obtain ⟨c,hc⟩ := h.mse_exists b
  have : Nonempty (Subtype P) := ⟨⟨c,hc⟩⟩
  change _ = ENNReal.ofReal (sInf (M.costSet p b))
  rw [he,sInf_range,ENNReal.ofReal_iInf,iInf_subtype]
  rfl

def realRate (M : Model) (p : Triple) (b : ℝ) := realCost M p b / b

theorem Valid.normalizedCost_eq (h : M.Valid) (p : Triple) (hb : 0 < b) :
    M.normalizedCost p b = ENNReal.ofReal (M.realRate p b) := by
  rw [normalizedCost,h.operationalCost_eq,realRate,ENNReal.ofReal_div_of_pos hb]

theorem Valid.normalizedCost_toReal (h : M.Valid) (hp : 0 ≤ p) (hb : 0 < b) :
    (M.normalizedCost p b).toReal = M.realRate p b := by
  rw [h.normalizedCost_eq p hb,realRate,ENNReal.toReal_ofReal
    (div_nonneg (h.realCost_nonneg hp b) hb.le)]

theorem feasibleAt.realRate_le (hp : 0 ≤ p) (hb : 0 < b) {ε : ℝ}
    (h : M.feasibleAt M.MSE a b ε) : M.realRate p b ≤ cost p (a + fun _ => ε) := by
  obtain ⟨c,hf,hm,hl⟩ := h
  refine (div_le_div_of_nonneg_right (realCost_le hp hf hm) hb.le).trans ?_
  rw [← cost_div]
  refine cost_mono hp fun i => (div_le_iff₀ hb).mpr ?_
  simpa [add_mul] using hl i

theorem full.realRate_eventually_lt (hp : 0 ≤ p) (ha : a ∈ M.full M.MSE)
    {r : ℝ} (hr : cost p a < r) : ∀ᶠ b in atTop, M.realRate p b < r := by
  have ht : Tendsto (fun e : ℝ => cost p (a + fun _ => e)) (𝓝[>] 0) (𝓝 (cost p a)) := by
    have ht' : Continuous (fun e : ℝ => cost p (a + fun _ => e)) := by fun_prop
    simpa only [← Pi.zero_def,add_zero] using (ht'.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  have hepos : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
  obtain ⟨e,he,he'⟩ := (hepos.and (ht.eventually_lt_const hr)).exists
  filter_upwards [(full_iff.mp ha).2 e he,eventually_gt_atTop 0] with b hb hb'
  exact (hb.realRate_le hp hb').trans_lt he'

theorem Valid.normalizedCost_bounded (h : M.Valid) (hp : 0 ≤ p) :
    ∃ K : ℝ, ∀ᶠ b in atTop, M.normalizedCost p b ≤ ENNReal.ofReal K := by
  let := h.prob
  have hr := M.full_uniform_subset_mse (h.raw_overhead.full M.rawBudget_nonneg)
  refine ⟨cost p M.rawBudget + 1,?_⟩
  filter_upwards [full.realRate_eventually_lt hp hr (lt_add_one _),eventually_gt_atTop 0]
    with b hb hb'
  rw [h.normalizedCost_eq p hb']
  exact ENNReal.ofReal_le_ofReal hb.le

theorem Valid.lowerCost_lt_top (h : M.Valid) (hp : 0 ≤ p) : M.lowerCost p < ∞ := by
  obtain ⟨K,hK⟩ := h.normalizedCost_bounded hp
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := K))
  exact liminf_le_of_le (h := fun x hx => by
    obtain ⟨_,hl,hu⟩ := (hx.and hK).exists
    exact hl.trans hu)

theorem Valid.lowerCost_eq (h : M.Valid) (hp : 0 ≤ p) :
    M.lowerCost p = ENNReal.ofReal (liminf (M.realRate p) atTop) := by
  obtain ⟨K,hK⟩ := h.normalizedCost_bounded hp
  have he : M.realRate p =ᶠ[atTop] fun b => (M.normalizedCost p b).toReal :=
    (eventually_gt_atTop 0).mono fun _ hb => (h.normalizedCost_toReal hp hb).symm
  rw [liminf_congr he,ENNReal.liminf_toReal_eq ENNReal.ofReal_ne_top hK]
  exact (ENNReal.ofReal_toReal (h.lowerCost_lt_top hp).ne).symm

theorem Valid.realRate_tendsto_iff (h : M.Valid) (hp : 0 ≤ p) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (M.realRate p) atTop (𝓝 r) ↔
      Tendsto (M.normalizedCost p) atTop (𝓝 (ENNReal.ofReal r)) := by
  constructor
  · exact fun ht => (ENNReal.tendsto_ofReal ht).congr'
      ((eventually_gt_atTop 0).mono fun _ hb => (h.normalizedCost_eq p hb).symm)
  · intro ht
    have he := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
    rw [ENNReal.toReal_ofReal hr] at he
    exact he.congr' ((eventually_gt_atTop 0).mono fun _ hb => h.normalizedCost_toReal hp hb)

end Model

theorem finitePrice : Plan.finitePrice := by
  refine fun M h p hp => ⟨fun b => ?_,h.normalizedCost_bounded hp,h.lowerCost_lt_top hp⟩
  rw [h.operationalCost_eq]
  exact ENNReal.ofReal_lt_top

theorem realPriceAgreement : Plan.realPriceAgreement :=
  fun _ h p hp => ⟨h.operationalCost_eq p,h.lowerCost_eq hp,
    fun _ hr => h.realRate_tendsto_iff hp hr⟩

end ThreeSensors
