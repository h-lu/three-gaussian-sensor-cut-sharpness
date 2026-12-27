module

public import Solution.EntropyBound
public import Solution.Regression
public import Solution.Sequence

/-! The operational cut converse for every randomized encoder and decoder. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Module
open scoped unitInterval
namespace ThreeSensors.Model

variable (M : Model) (c : M.Policy) (S : Finset Sensor)

/-- Only the messages inside the cut. -/
def inside (ω : M.Trial) (i : S) : Word := M.messages c ω i.val

@[fun_prop] theorem measurable_inside : Measurable (M.inside c S) :=
  Measurable.of_eval fun i => (M.measurable_messages c).eval (a := i.val)

theorem tupleLength_inside (ω : M.Trial) :
    tupleLength (M.inside c S ω) = ∑ i ∈ S, M.bits c i ω :=
  Finset.sum_coe_sort S (fun i => M.bits c i ω)

/-- Try a candidate inside tuple using the actual outside observations and
the four seeds as side information. -/
def tryDecode (a : S → Word) (z : Readings M.m × Seeds) : Vec M.s :=
  c.decode ((fun i => if h : i ∈ S then a ⟨i,h⟩ else c.send i (z.1 i,z.2.1 i)),z.2.2)

@[fun_prop] theorem measurable_tryDecode (a : S → Word) : Measurable (M.tryDecode c S a) := by
  refine c.decode_measurable.comp (Measurable.prodMk (Measurable.of_eval fun i => ?_)
    measurable_snd.snd)
  by_cases hi : i ∈ S
  · simp only [dite_eq_left hi]
    exact measurable_const
  · simp only [dite_eq_right hi]
    exact (c.send_measurable i).comp (measurable_fst.eval.prodMk measurable_snd.fst.eval)

theorem tryDecode_inside (ω : M.Trial) :
    M.tryDecode c S (M.inside c S ω) (M.outside S ω.1,ω.2) =
      c.decode (M.messages c ω,ω.2.2) := by
  unfold tryDecode
  congr 2
  funext i
  by_cases hi : i ∈ S <;> simp [hi,inside,outside,messages]

variable {M c}

theorem FiniteLengths.integrable_inside (hc : M.FiniteLengths c) :
    Integrable (fun ω => tupleLength (M.inside c S ω)) M.law := by
  simp only [tupleLength_inside]
  exact integrable_finsetSum S (fun i _ => hc i)

theorem FiniteLengths.integral_inside (hc : M.FiniteLengths c) :
    (∫ ω, tupleLength (M.inside c S ω) ∂M.law) = ∑ i ∈ S, M.lengths c i := by
  simp only [tupleLength_inside]
  exact integral_finsetSum S (fun i _ => hc i)

open Gaussian

theorem Valid.cut_test (h : M.Valid) :
    ∃ A C : ℝ, 0 ≤ A ∧ 0 ≤ C ∧ ∀ (c : M.Policy) (b : ℝ) (a : S → Word),
      (∫ ω in {ω | M.inside c S ω = a}, test (M.cutRank S) A b (M.error c ω) ∂M.law) ≤ C := by
  let := h.1
  obtain ⟨L,R,hx,hg,hs,_,hi⟩ := h.cut_residual S
  obtain ⟨A,C,hA,hC,ht⟩ := test_bound _ hs
  refine ⟨A,C,hA,hC,fun c b a => ?_⟩
  let Z (z : Readings M.m × Seeds) := M.tryDecode c S a z - L z.1
  have hm : Measurable Z := (M.measurable_tryDecode c S a).sub
    (L.continuous_of_finiteDimensional.measurable.comp measurable_fst)
  let e (ω : M.Trial) := ‖R ω.1 - Z (M.outside S ω.1,ω.2)‖
  have hR := R.continuous_of_finiteDimensional.measurable
  have hV := (M.outside S).continuous_of_finiteDimensional.measurable
  have he : Measurable e := ((hR.comp measurable_fst).sub
    (hm.comp ((hV.comp measurable_fst).prodMk measurable_snd))).norm
  have ha : MeasurableSet {ω | M.inside c S ω = a} :=
    M.measurable_inside c S (measurableSet_singleton a)
  have heq (ω : M.Trial) (hω : M.inside c S ω = a) : M.error c ω = e ω := by
    unfold e Z error
    rw [← hω,tryDecode_inside,hx,norm_sub_rev]
    congr 1
    abel
  rw [setIntegral_congr_fun ha (g := fun ω => test (M.cutRank S) A b (e ω))
    (fun ω hω => congrArg _ (heq ω hω))]
  exact (integral_mono_measure Measure.restrict_le_self
    (.of_forall fun _ => (test_pos _ _ _ _).le) (integrable_test he _ hA b)).trans
      (test_independent (ν := seedLaw) hR hV hi hA ht hm b)

/-- Each cut has a fixed constant, independent of precision, policy, and
the countable alphabets. This includes the empty cut and cuts of rank zero. -/
theorem Valid.cut_bound (h : M.Valid) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (b : ℝ) (c : M.Policy), M.FiniteLengths c → M.MSE b c →
      (M.cutRank S : ℝ) * b ≤ (∑ i ∈ S, M.lengths c i) + K := by
  let := h.prob
  obtain ⟨A,C,hA,hC,ht⟩ := h.cut_test S
  refine ⟨_,div_nonneg (add_nonneg hA hC) log_two_pos.le,fun b c hf hm => ?_⟩
  rw [← hf.integral_inside]
  exact entropy_bound (B := fun i : S => c.alphabet i.val)
    (fun i => c.prefixFree _) (fun i => c.nonemptyWords _) (fun ω i => c.send_mem i.val _)
    (M.measurable_inside c S) (hf.integrable_inside S) hA hC (M.measurable_error c) hm.1 hm.2
    (ht c b)

theorem Valid.sequential_subset_cuts (h : M.Valid) : M.sequential M.MSE ⊆ M.cuts := by
  intro a ha S
  obtain ⟨r,hr⟩ := sequential_iff_run.mp ha
  obtain ⟨K,_,hk⟩ := h.cut_bound S
  exact r.sum_upper_const (K := K) (fun i _ => hr i)
    (.of_forall fun n => hk _ _ (r.finite n) (r.meets n))

theorem Valid.full_subset_cuts (h : M.Valid) : M.full M.MSE ⊆ M.cuts :=
  (M.full_subset_sequential _).trans h.sequential_subset_cuts

end ThreeSensors.Model
