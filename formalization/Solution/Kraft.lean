module

public import Solution.Experiment
public import Mathlib.InformationTheory.Coding.KraftMcMillan

/-! Kraft weights for arbitrary finite subcollections of the joint word alphabet.
Passing to a countable union applies the bound to untruncated policies. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory InformationTheory
namespace ThreeSensors

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

def mass (w : Word) : ℝ := (1/2 : ℝ)^w.length

theorem mass_pos (w : Word) : 0 < mass w := by unfold mass; positivity

theorem mass_eq (w : Word) :
    mass w = Real.exp (-Real.log 2 * (w.length : ℝ)) := by
  rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num)]
  simp [mass]

theorem kraft {A : Set Word} (h : IsPrefixFree A) (h' : [] ∉ A)
    {s : Finset Word} (hs : (s : Set Word) ⊆ A) : ∑ w ∈ s, mass w ≤ 1 := by
  have ht := (h.anti hs).isUniquelyDecodable (fun he => h' (hs he))
  simpa [mass] using ht.finsetSum_one_div_card_pow_length_le_one

section
variable {ι : Type} [Fintype ι]

def tupleLength (w : ι → Word) : ℝ := ∑ i, ((w i).length : ℝ)

theorem tupleLength_nonneg (w : ι → Word) : 0 ≤ tupleLength w :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem tuple_mass (w : ι → Word) :
    Real.exp (-Real.log 2 * tupleLength w) = ∏ i, mass (w i) := by
  simp only [tupleLength,Finset.mul_sum,Real.exp_sum,mass_eq]

theorem tuple_kraft {A : ι → Set Word}
    (h : ∀ i, IsPrefixFree (A i)) (h' : ∀ i, [] ∉ A i)
    {s : Finset (ι → Word)} (hs : ∀ w ∈ s, ∀ i, w i ∈ A i) :
    ∑ w ∈ s, Real.exp (-Real.log 2 * tupleLength w) ≤ 1 := by
  classical
  let T i := s.image fun w => w i
  let f i (w : T i) := mass w.val
  have he (i) : ∑ w : T i, f i w ≤ 1 := by
    rw [show f i = fun w => mass w.val from rfl,Finset.sum_coe_sort]
    apply kraft (h i) (h' i)
    intro w hw
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hw
    exact hs u hu _
  let g (w : s) : (i : ι) → T i := fun i =>
    ⟨w.val i,Finset.mem_image.mpr ⟨_,w.property,rfl⟩⟩
  have hg : Function.Injective g :=
    fun _ _ e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i))
  simp only [tuple_mass]
  rw [← Finset.sum_coe_sort]
  calc
    _ = ∑ w ∈ Finset.univ.image g, ∏ i, f i (w i) := by rw [Finset.sum_image hg.injOn]
    _ ≤ ∑ w : (i : ι) → T i, ∏ i, f i (w i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.prod_nonneg fun _ _ => (mass_pos _).le)
    _ = ∏ i, ∑ w, f i w := (Fintype.prod_sum f).symm
    _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => Finset.sum_nonneg fun _ _ =>
      (mass_pos _).le) (fun i _ => he i)

end

/-- The expected value of a test picked by a countable message can be charged
against the Kraft weights, one fiber at a time. -/
theorem integral_chosen_le {Ω W : Type*} [MeasurableSpace Ω] [Countable W]
    {μ : Measure Ω} {w : Ω → W} {q : W → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ a, MeasurableSet {x | w x = a})
    (hq : ∀ s : Finset W, (∀ a ∈ s, a ∈ Set.range w) → ∑ a ∈ s, q a ≤ 1)
    {f : Ω → ℝ} (hf : Integrable f μ)
    (h : ∀ a, (∫ x in {x | w x = a}, f x ∂μ) ≤ C * q a) : (∫ x, f x ∂μ) ≤ C := by
  classical
  let S (a : Set.range w) := {x | w x = a.val}
  have he : ⋃ a, S a = Set.univ :=
    Set.iUnion_eq_univ_iff.mpr fun x => ⟨⟨w x,x,rfl⟩,rfl⟩
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun x hx hy => hab
      (Subtype.ext ((show w x = a.val from hx).symm.trans hy))
  rw [← setIntegral_univ,← he,integral_iUnion (s := S) (fun a => hm a.val) hd hf.integrableOn]
  refine tsum_le_of_sum_le' hC fun s => ?_
  calc
    _ ≤ ∑ a ∈ s, C * q a.val := Finset.sum_le_sum fun a _ => h a.val
    _ = C * ∑ a ∈ s.image Subtype.val, q a := by
      rw [Finset.sum_image Subtype.val_injective.injOn,Finset.mul_sum]
    _ ≤ C := mul_le_of_le_one_right hC (hq _ (by
      intro a ha
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      exact x.property))

end ThreeSensors
