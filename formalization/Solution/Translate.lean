module

public import Solution.OutputLaw
public import Solution.Rates

/-! Translation acts on every local reading and on the output. It leaves each
word unchanged on corresponding inputs, even off sets of full measure. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology unitInterval ENNReal

namespace ThreeSensors
namespace Model
variable (M : Model)

abbrev withLaw (ν : Measure M.X) : Model := {M with μ := ν}

/-- At an input shifted by `t`, locally remove the shift and restore it after decoding. -/
def shift (t : M.X) (ν : Measure M.X) (c : M.Policy) : (M.withLaw ν).Policy where
  alphabet := c.alphabet
  prefixFree := c.prefixFree
  nonemptyWords := c.nonemptyWords
  send i z := c.send i (z.1 - M.reading i t, z.2)
  send_measurable i :=
    (c.send_measurable i).comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)
  send_mem i _ := c.send_mem i _
  decode z := c.decode z + M.F t
  decode_measurable := c.decode_measurable.add measurable_const

variable (t : M.X) (ν : Measure M.X) (c : M.Policy)

theorem messages_shift (x : M.X) (u : Seeds) :
    (M.withLaw ν).messages (M.shift t ν c) (x+t,u) = M.messages c (x,u) := by
  funext i
  change c.send i (M.reading i (x+t) - M.reading i t,u.1 i) = c.send i (M.reading i x,u.1 i)
  rw [map_add,add_sub_cancel_right]

theorem error_shift (x : M.X) (u : Seeds) :
    (M.withLaw ν).error (M.shift t ν c) (x+t,u) = M.error c (x,u) := by
  unfold error
  rw [messages_shift]
  change ‖c.decode (M.messages c (x,u),u.2) + M.F t - M.F (x + t)‖ = _
  rw [map_add,add_sub_add_right_eq_sub]

theorem deterministic_shift :
    (M.withLaw ν).Deterministic (M.shift t ν c) ↔ M.Deterministic c := by
  constructor
  · rintro ⟨hs,hd⟩
    constructor
    · intro i x u v
      have h := hs i (x + M.reading i t) u v
      change c.send i (x + M.reading i t - M.reading i t,u) =
        c.send i (x + M.reading i t - M.reading i t,v) at h
      rwa [add_sub_cancel_right] at h
    · exact fun w u v => add_right_cancel (hd w u v)
  · rintro ⟨hs,hd⟩
    exact ⟨fun i x u v => hs i (x - M.reading i t) u v,
      fun w u v => congrArg (· + M.F t) (hd w u v)⟩

theorem uniform_shift (b : ℝ) :
    (M.withLaw ν).Uniform b (M.shift t ν c) ↔ M.Uniform b c := by
  rw [Uniform,Uniform,M.deterministic_shift]
  refine and_congr_right' ⟨fun h x u => ?_,fun h x u => ?_⟩
  · rw [← M.error_shift t ν]
    exact h _ _
  · have he := M.error_shift t ν c (x - t) u
    rw [sub_add_cancel] at he
    exact he.trans_le (h _ _)

theorem law_shift (hν : ν = M.μ.map (fun x => x + t)) :
    (M.withLaw ν).law = M.law.map (fun ω => (ω.1+t,ω.2)) := by
  have h := Measure.map_prod_map M.μ seedLaw
    (measurable_id'.add (measurable_const (a := t))) measurable_id
  rw [Measure.map_id] at h
  change ν.prod seedLaw = _
  rw [hν]
  exact h

theorem translates_of_map_add (hν : ν = M.μ.map (fun x => x + t)) :
    Plan.translatesPolicies M (M.withLaw ν) := by
  intro c hc
  let d := M.shift t ν c
  have hm : Measurable (fun ω : M.Trial => (ω.1+t,ω.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  have hb (i : Sensor) : (M.withLaw ν).law.map ((M.withLaw ν).bits d i) =
      M.law.map (M.bits c i) := by
    rw [M.law_shift t ν hν,Measure.map_map ((M.withLaw ν).measurable_bits d i) hm]
    apply congrArg (fun f => M.law.map f)
    funext ω
    change (((M.withLaw ν).messages (M.shift t ν c) (ω.1+t,ω.2) i).length : ℝ) = _
    rw [M.messages_shift]
    rfl
  obtain ⟨hf,hl⟩ := lengths_of_map_eq (c := d) (d := c) hb
  refine ⟨d,hf.mpr hc,hl,?_,M.uniform_shift t ν c⟩
  rw [M.law_shift t ν hν, Measure.map_map ((M.withLaw ν).measurable_error d) hm]
  exact congrArg (fun f => M.law.map f) (funext fun ω => M.error_shift t ν c ω.1 ω.2)

theorem translates_both (hν : ν = M.μ.map (fun x => x + t)) :
    Plan.translatesPolicies M (M.withLaw ν) ∧ Plan.translatesPolicies (M.withLaw ν) M := by
  refine ⟨M.translates_of_map_add t ν hν,?_⟩
  apply (M.withLaw ν).translates_of_map_add (-t) M.μ
  change M.μ = ν.map (fun x => x + -t)
  rw [hν,Measure.map_map (by fun_prop) (by fun_prop)]
  simp [Function.comp_def]

end Model

namespace Plan
variable {M N : Model}

/-- Transfer of one admissible policy at one precision. -/
theorem translatesPolicies.feasible (h : translatesPolicies M N)
    {c : M.Policy} (hc : M.FiniteLengths c) :
    ∃ d : N.Policy, N.FiniteLengths d ∧ N.lengths d = M.lengths c ∧
      (∀ b, M.MSE b c ↔ N.MSE b d) ∧ (∀ b, M.AlmostSure b c ↔ N.AlmostSure b d) ∧
      ∀ b, M.Uniform b c ↔ N.Uniform b d := by
  obtain ⟨d,hf,hl,he,hu⟩ := h c hc
  exact ⟨d,hf,hl,Model.mse_of_map_eq he.symm,Model.almostSure_of_map_eq he.symm,
    fun b => (hu b).symm⟩

theorem translatesPolicies.cost_le (h : translatesPolicies M N) (p : Triple) (b : ℝ) :
    N.operationalCost p b ≤ M.operationalCost p b := by
  refine le_iInf fun c => le_iInf fun hc => ?_
  obtain ⟨d,hf,hl,he,_⟩ := h.feasible hc.1
  exact iInf_le_of_le d (iInf_le_of_le ⟨hf,(he b).mp hc.2⟩ (by rw [hl]))

theorem translatesPolicies.cost_eq (h : translatesPolicies M N) (h' : translatesPolicies N M)
    (p : Triple) (b : ℝ) : M.operationalCost p b = N.operationalCost p b :=
  le_antisymm (h'.cost_le p b) (h.cost_le p b)

theorem translatesPolicies.lowerCost_eq (h : translatesPolicies M N)
    (h' : translatesPolicies N M) (p : Triple) : M.lowerCost p = N.lowerCost p := by
  unfold Model.lowerCost Model.normalizedCost
  simp only [h.cost_eq h' p]

/-- Transfer an admissible experiment without changing its little-o terms. -/
theorem along_transfer {C : ℝ → M.Policy → Prop} {D : ℝ → N.Policy → Prop}
    (ht : ∀ c : M.Policy, M.FiniteLengths c → ∃ d : N.Policy, N.FiniteLengths d ∧
      N.lengths d = M.lengths c ∧ ∀ b, C b c ↔ D b d)
    {ι : Type} {l : Filter ι} {b : ι → ℝ} {a : Triple} (h : M.Along C a l b) :
    N.Along D a l b := by
  obtain ⟨g,hg,hc⟩ := h
  refine ⟨g,hg,?_⟩
  filter_upwards [hc] with n hn
  obtain ⟨c,hf,hC,hR⟩ := hn
  obtain ⟨d,hd,he,ht'⟩ := ht c hf
  exact ⟨d,hd,(ht' _).mp hC,he.symm ▸ hR⟩

theorem translatesPolicies.mse_along (h : translatesPolicies M N) {ι : Type} {l : Filter ι}
    {b : ι → ℝ} {a : Triple} (hc : M.Along M.MSE a l b) : N.Along N.MSE a l b := by
  refine along_transfer (fun c hf => ?_) hc
  obtain ⟨d,hd,he,ht,_⟩ := h.feasible hf
  exact ⟨d,hd,he,ht⟩

theorem translatesPolicies.ae_along (h : translatesPolicies M N) {ι : Type} {l : Filter ι}
    {b : ι → ℝ} {a : Triple} (hc : M.Along M.AlmostSure a l b) :
    N.Along N.AlmostSure a l b := by
  refine along_transfer (fun c hf => ?_) hc
  obtain ⟨d,hd,he,_,ht,_⟩ := h.feasible hf
  exact ⟨d,hd,he,ht⟩

theorem translatesPolicies.uniform_along (h : translatesPolicies M N) {ι : Type} {l : Filter ι}
    {b : ι → ℝ} {a : Triple} (hc : M.Along M.Uniform a l b) : N.Along N.Uniform a l b := by
  refine along_transfer (fun c hf => ?_) hc
  obtain ⟨d,hd,he,_,_,ht⟩ := h.feasible hf
  exact ⟨d,hd,he,ht⟩

theorem translatesPolicies.regions (h : translatesPolicies M N) (h' : translatesPolicies N M) :
    M.full M.MSE = N.full N.MSE ∧ M.sequential M.MSE = N.sequential N.MSE ∧
    M.full M.AlmostSure = N.full N.AlmostSure ∧
    M.sequential M.AlmostSure = N.sequential N.AlmostSure ∧
    M.full M.Uniform = N.full N.Uniform ∧ M.sequential M.Uniform = N.sequential N.Uniform := by
  have hm {ι : Type} {l : Filter ι} {b : ι → ℝ} {a : Triple} :
      M.Along M.MSE a l b ↔ N.Along N.MSE a l b := ⟨h.mse_along,h'.mse_along⟩
  have he {ι : Type} {l : Filter ι} {b : ι → ℝ} {a : Triple} :
      M.Along M.AlmostSure a l b ↔ N.Along N.AlmostSure a l b := ⟨h.ae_along,h'.ae_along⟩
  have hu {ι : Type} {l : Filter ι} {b : ι → ℝ} {a : Triple} :
      M.Along M.Uniform a l b ↔ N.Along N.Uniform a l b := ⟨h.uniform_along,h'.uniform_along⟩
  simp only [Model.full,Model.sequential,hm,he,hu,and_self]

end Plan
end ThreeSensors
