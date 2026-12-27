module

public import Solution.Cost
public import Solution.Pencil

/-! The geometry of (2.2), including price vectors with vanishing components. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology

namespace ThreeSensors

theorem cost_strict {p a b : Triple} (hp : ∀ i, 0 < p i) (hab : a ≤ b) (hne : a ≠ b) :
    cost p a < cost p b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hab j) (hp j).le)
    ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left ((hab i).lt_of_ne hi) (hp i)⟩

namespace Model
variable {M : Model} {p a a' : Triple}

theorem cuts_nonneg (h : a ∈ M.cuts) : 0 ≤ a := by
  intro i
  have hi := h {i}
  rw [Finset.sum_singleton] at hi
  exact (Nat.cast_nonneg _).trans hi

theorem cuts_mono (h : a ∈ M.cuts) (hle : a ≤ a') : a' ∈ M.cuts :=
  fun S => (h S).trans (Finset.sum_le_sum fun i _ => hle i)

theorem convex_cuts (M : Model) : Convex ℝ M.cuts := by
  intro a ha b hb r t hr ht he S
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  have h := add_le_add (mul_le_mul_of_nonneg_left (ha S) hr)
    (mul_le_mul_of_nonneg_left (hb S) ht)
  rwa [← add_mul,he,one_mul] at h

theorem closed_cuts (M : Model) : IsClosed M.cuts := by
  simp only [cuts,Set.ofPred_forall]
  exact isClosed_iInter fun S => isClosed_le continuous_const (by fun_prop)

theorem top_cut (M : Model) : (fun _ : Sensor => (M.s : ℝ)) ∈ M.cuts := by
  intro S
  rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  · exact (Nat.cast_le.mpr (M.cutRank_le S)).trans
      (Finset.single_le_sum (f := fun _ => (M.s : ℝ)) (fun _ _ => Nat.cast_nonneg _) hi)

theorem cuts_clip (h : a ∈ M.cuts) : (fun i => min (a i) (M.s : ℝ)) ∈ M.cuts := by
  have hn := cuts_nonneg h
  intro S
  by_cases he : ∀ i ∈ S, a i ≤ M.s
  · exact (h S).trans_eq (Finset.sum_congr rfl fun i hi => (min_eq_left (he i hi)).symm)
  · push Not at he
    obtain ⟨i,hi,he⟩ := he
    have ht := Finset.single_le_sum (s := S) (f := fun j => min (a j) (M.s : ℝ))
      (fun j _ => le_min (hn j) (Nat.cast_nonneg _)) hi
    rw [min_eq_right he.le] at ht
    exact (Nat.cast_le.mpr (M.cutRank_le S)).trans ht

/-- A cut-price minimum is attained even if the minimizing face is unbounded. -/
theorem least_cutMinimum (M : Model) (hp : 0 ≤ p) :
    IsLeast (cost p '' M.cuts) (M.cutMinimum p) := by
  let u : Triple := fun _ => (M.s : ℝ)
  have hc : IsCompact (M.cuts ∩ Set.Icc 0 u) :=
    isCompact_Icc.inter_left M.closed_cuts
  have hn : (M.cuts ∩ Set.Icc 0 u).Nonempty :=
    ⟨u,M.top_cut,cuts_nonneg M.top_cut,le_rfl⟩
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hn (continuous_cost p).continuousOn
  have h : IsLeast (cost p '' M.cuts) (cost p a) := by
    refine ⟨⟨a,ha.1,rfl⟩,?_⟩
    rintro _ ⟨b,hb,rfl⟩
    have he : (fun i => min (b i) (M.s : ℝ)) ∈ M.cuts ∩ Set.Icc 0 u :=
      ⟨cuts_clip hb,cuts_nonneg (cuts_clip hb),fun _ => min_le_right _ _⟩
    exact (hmin he).trans (cost_mono hp fun _ => min_le_left _ _)
  rwa [cutMinimum,h.csInf_eq]

theorem cutMinimum_nonneg (M : Model) (hp : 0 ≤ p) : 0 ≤ M.cutMinimum p := by
  obtain ⟨a,ha,he⟩ := (M.least_cutMinimum hp).1
  exact (cost_nonneg hp (cuts_nonneg ha)).trans_eq he

theorem cutMinimum_le (hp : 0 ≤ p) (h : a ∈ M.cuts) : M.cutMinimum p ≤ cost p a :=
  (M.least_cutMinimum hp).2 ⟨a,h,rfl⟩

theorem face_nonempty (M : Model) (hp : 0 ≤ p) : (M.face p).Nonempty := by
  obtain ⟨a,ha,he⟩ := (M.least_cutMinimum hp).1
  exact ⟨a,ha,he⟩

theorem face_minimal (M : Model) (hp : ∀ i, 0 < p i) : M.face p ⊆ M.minimal := by
  rintro a ⟨ha,he⟩
  refine ⟨ha,fun b hb hle => ?_⟩
  by_contra h
  exact (cost_strict hp hle h).not_ge (he.trans_le (cutMinimum_le (fun i => (hp i).le) hb))

theorem exists_minimal_le (h : a ∈ M.cuts) : ∃ b ∈ M.minimal, b ≤ a := by
  have hc : IsCompact (M.cuts ∩ Set.Icc 0 a) := isCompact_Icc.inter_left M.closed_cuts
  have hn : (M.cuts ∩ Set.Icc 0 a).Nonempty := ⟨a,h,cuts_nonneg h,le_rfl⟩
  obtain ⟨b,hb,hmin⟩ := hc.exists_isMinOn hn (continuous_cost (fun _ => 1)).continuousOn
  refine ⟨b,⟨hb.1,fun c hc hle => ?_⟩,hb.2.2⟩
  by_contra hne
  exact (cost_strict (p := fun _ => 1) (fun _ => zero_lt_one) hle hne).not_ge
    (hmin ⟨hc,cuts_nonneg hc,hle.trans hb.2.2⟩)

theorem vertex_minimal (M : Model) : M.cuts.extremePoints ℝ ⊆ M.minimal := by
  rintro a ⟨ha,he⟩
  refine ⟨ha,fun b hb hle => ?_⟩
  let c : Triple := fun i => 2*a i - b i
  have hc : c ∈ M.cuts := cuts_mono ha (by intro i; unfold c; linarith [hle i])
  apply he hb hc
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,c]
  ring

def tight (M : Model) (a : Triple) (S : Finset Sensor) : Prop :=
  ∑ i ∈ S, a i = (M.cutRank S : ℝ)

theorem minimal_iff (h : a ∈ M.cuts) : a ∈ M.minimal ↔
    ∀ i, ∃ S : Finset Sensor, i ∈ S ∧ M.tight a S := by
  constructor
  · intro ha i
    by_contra he
    push Not at he
    let f (r : ℝ) : Triple := fun j => if j = i then a j - r else a j
    have hf : ∀ᶠ r : ℝ in 𝓝 0, f r ∈ M.cuts := by
      apply eventually_all.mpr
      intro S
      by_cases hi : i ∈ S
      · have hs : (M.cutRank S : ℝ) < ∑ j ∈ S, a j := (h S).lt_of_ne (Ne.symm (he S hi))
        have hc : Continuous (fun r => ∑ j ∈ S, f r j) := by
          apply continuous_finsetSum
          intro j _
          unfold f
          by_cases hji : j = i <;> simp [hji] <;> fun_prop
        exact (hc.continuousAt.eventually_const_lt (by simpa [f] using hs)).mono fun _ hx => hx.le
      · exact .of_forall fun _ => (h S).trans_eq (Finset.sum_congr rfl fun j hj =>
          (ite_eq_right (show j ≠ i by rintro rfl; exact hi hj)).symm)
    have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    obtain ⟨r,hr,hf'⟩ := (hp.and (hf.filter_mono nhdsWithin_le_nhds)).exists
    have hle : f r ≤ a := by
      intro j
      unfold f
      split <;> linarith
    have heq := congrFun (ha.2 _ hf' hle) i
    simp [f,hr.ne'] at heq
  · intro ht
    refine ⟨h,fun b hb hle => ?_⟩
    funext i
    obtain ⟨S,hi,hS⟩ := ht i
    exact (hle i).eq_of_not_lt fun hlt =>
      (Finset.sum_lt_sum (fun i _ => hle i) ⟨i,hi,hlt⟩).not_ge (hS.trans_le (hb S))

end Model
end ThreeSensors
