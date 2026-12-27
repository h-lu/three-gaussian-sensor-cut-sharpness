module

public import Solution.Experiment
import Mathlib.Tactic.Linarith

/-! Real precision, simultaneous small remainders and restriction to sequences. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Asymptotics
open scoped Topology

namespace ThreeSensors.Model
variable {M : Model} {C D : ℝ → M.Policy → Prop} {a a' : Triple}
  {ι κ : Type} {l : Filter ι} {b : ι → ℝ}

theorem Along.comp {l' : Filter κ} {f : κ → ι}
    (h : M.Along C a l b) (hf : Tendsto f l' l) : M.Along C a l' (b ∘ f) := by
  obtain ⟨g,hg,hc⟩ := h
  exact ⟨fun i => g i ∘ f,fun i => (hg i).comp_tendsto hf,hf.eventually hc⟩

theorem full_subset_sequential (M : Model) (C : ℝ → M.Policy → Prop) :
    M.full C ⊆ M.sequential C := by
  rintro a ⟨ha,h⟩
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact ⟨ha,_,ht,h.comp ht⟩

theorem Along.weaken (h : M.Along C a l b)
    (hw : ∀ r c, M.FiniteLengths c → C r c → D r c) : M.Along D a l b := by
  obtain ⟨g,hg,hc⟩ := h
  refine ⟨g,hg,?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨c,hf,hC,he⟩ := hn
  exact ⟨c,hf,hw _ c hf hC,he⟩

theorem Along.mono (h : M.Along C a l b) (hb : Tendsto b l atTop)
    (ha : a ≤ a') : M.Along C a' l b := by
  obtain ⟨g,hg,hc⟩ := h
  refine ⟨g,hg,?_⟩
  filter_upwards [hc, hb.eventually (eventually_ge_atTop 0)] with n hn hn'
  obtain ⟨c,hf,hC,he⟩ := hn
  exact ⟨c,hf,hC,fun i => (he i).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (ha i) hn') _)⟩

theorem full_mono (h : a ∈ M.full C) (ha : a ≤ a') : a' ∈ M.full C :=
  ⟨h.1.trans ha,h.2.mono tendsto_id ha⟩

theorem sequential_mono (h : a ∈ M.sequential C) (ha : a ≤ a') :
    a' ∈ M.sequential C := by
  obtain ⟨hn,b,hb,hc⟩ := h
  exact ⟨hn.trans ha,b,hb,hc.mono hb ha⟩

theorem full_weaken (hw : ∀ r c, M.FiniteLengths c → C r c → D r c) :
    M.full C ⊆ M.full D := fun _ h => ⟨h.1,h.2.weaken hw⟩

theorem sequential_weaken (hw : ∀ r c, M.FiniteLengths c → C r c → D r c) :
    M.sequential C ⊆ M.sequential D := by
  rintro a ⟨ha,b,hb,hc⟩
  exact ⟨ha,b,hb,hc.weaken hw⟩

theorem full_uniform_subset_ae (M : Model) : M.full M.Uniform ⊆ M.full M.AlmostSure :=
  full_weaken fun _ _ _ h => h.almostSure

theorem full_ae_subset_mse (M : Model) [IsProbabilityMeasure M.μ] :
    M.full M.AlmostSure ⊆ M.full M.MSE :=
  full_weaken fun _ _ _ h => h.mse

theorem full_uniform_subset_mse (M : Model) [IsProbabilityMeasure M.μ] :
    M.full M.Uniform ⊆ M.full M.MSE :=
  full_weaken fun _ _ _ h => h.mse

theorem sequential_ae_subset_mse (M : Model) [IsProbabilityMeasure M.μ] :
    M.sequential M.AlmostSure ⊆ M.sequential M.MSE :=
  sequential_weaken fun _ _ _ h => h.mse

theorem BoundedOverhead.full (h : M.BoundedOverhead a) (ha : 0 ≤ a) :
    a ∈ M.full M.Uniform := by
  obtain ⟨K,_,hk⟩ := h
  exact ⟨ha,fun _ _ => K,fun _ => isLittleO_const_id_atTop K,hk⟩

/-- Here the tolerance is common, and is tested on a single admissible policy. -/
def feasibleAt (M : Model) (C : ℝ → M.Policy → Prop) (a : Triple) (b ε : ℝ) : Prop :=
  ∃ c : M.Policy, M.FiniteLengths c ∧ C b c ∧
    ∀ i, M.lengths c i ≤ a i * b + ε * b

theorem Along.feasibleAt (h : M.Along C a l b) (hb : Tendsto b l atTop)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, M.feasibleAt C a (b n) ε := by
  obtain ⟨g,hg,hc⟩ := h
  have he : ∀ᶠ n in l, ∀ i, ‖g i n‖ ≤ ε * ‖b n‖ :=
    eventually_all.mpr fun i => (hg i).bound hε
  filter_upwards [hc,he,hb.eventually (eventually_ge_atTop 0)] with n hn hen hbn
  obtain ⟨c,hf,hC,hR⟩ := hn
  refine ⟨c,hf,hC,fun i => (hR i).trans (add_le_add_right ?_ _)⟩
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg hbn] using hen i)

/-- Vanishing tolerance can be selected independently at each precision. The
infimum need not be attained. -/
theorem along_iff (hb : Tendsto b l atTop) :
    M.Along C a l b ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, M.feasibleAt C a (b n) ε := by
  refine ⟨fun h _ => h.feasibleAt hb,fun h => ?_⟩
  let S (n : ι) := {x : ℝ | 0 ≤ x ∧ M.feasibleAt C a (b n) x}
  have he : ∀ᶠ n in l, (S n).Nonempty :=
    (h 1 zero_lt_one).mono fun n hn => ⟨1,zero_le_one,hn⟩
  have ht : Tendsto (fun n => sInf (S n)) l (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun x hx => ?_,fun x hx => ?_⟩
    · exact he.mono fun n hn => hx.trans_le (le_csInf hn fun y hy => hy.1)
    · obtain ⟨y,hy,hyx⟩ := exists_between hx
      exact (h y hy).mono fun n hn =>
        (csInf_le (s := S n) ⟨0,fun z hz => hz.1⟩ ⟨hy.le,hn⟩).trans_lt hyx
  let g (n : ι) := sInf (S n) * b n + 1
  have hg : g =o[l] b :=
    (isLittleO_iff_exists_eq_mul.mpr ⟨_,ht,EventuallyEq.rfl⟩).add
      (isLittleO_const_left.mpr (.inr (tendsto_norm_atTop_atTop.comp hb)))
  refine ⟨fun _ => g,fun _ => hg,?_⟩
  filter_upwards [he,hb.eventually (eventually_gt_atTop 0)] with n hn hn'
  obtain ⟨y,⟨_,c,hf,hC,hR⟩,hy⟩ :=
    exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ (one_div_pos.mpr hn'))
  refine ⟨c,hf,hC,fun i => (hR i).trans (add_le_add_right ?_ _)⟩
  have ht' := mul_le_mul_of_nonneg_right hy.le hn'.le
  rwa [add_mul, div_mul_cancel₀ _ hn'.ne'] at ht'

theorem full_iff :
    a ∈ M.full C ↔ 0 ≤ a ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in atTop, M.feasibleAt C a r ε :=
  and_congr_right' (along_iff tendsto_id)

theorem sequential_iff :
    a ∈ M.sequential C ↔ 0 ≤ a ∧ ∀ ε : ℝ, 0 < ε → ∀ B : ℝ,
      ∃ r ≥ B, M.feasibleAt C a r ε := by
  constructor
  · rintro ⟨ha,b,hb,h⟩
    refine ⟨ha,fun ε hε B => ?_⟩
    obtain ⟨n,hn,hc⟩ :=
      ((hb.eventually (eventually_ge_atTop B)).and (h.feasibleAt hb hε)).exists
    exact ⟨b n,hn,hc⟩
  · rintro ⟨ha,h⟩
    choose r hr hc using fun n : ℕ => h (1 / (n + 1)) (by positivity) n
    have ht : Tendsto r atTop atTop :=
      tendsto_atTop_mono hr tendsto_natCast_atTop_atTop
    refine ⟨ha,r,ht,(along_iff ht).mpr fun ε hε => ?_⟩
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε]
      with n hn
    obtain ⟨c,hf,hC,hR⟩ := hc n
    exact ⟨c,hf,hC,fun i => (hR i).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hn ((Nat.cast_nonneg n).trans (hr n))) _)⟩

end ThreeSensors.Model
