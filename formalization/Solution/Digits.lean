module

public import Solution.ChooseGenerators
import Mathlib.Tactic.FinCases

/-! Local digit choices, including inactive slots. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Offsets
abbrev Digits (l : Counts) := Slot l → ℤ

def used (i : Sensor) : Kind → Prop
  | none => True
  | some S => i ∈ S.val

instance (i : Sensor) (ν : Kind) : Decidable (used i ν) := by
  cases ν <;> unfold used <;> infer_instance

def digitSet (l : Counts) (k : ℕ) (i : Sensor) : Finset (Digits l) :=
  Fintype.piFinset fun a : Slot l =>
    if used i a.1 then Finset.Ico (0 : ℤ) (2^k) else {0}

def places (l : Counts) (i : Sensor) : ℕ :=
  l none + ∑ S : Block, if i ∈ S.val then l (some S) else 0

variable {l : Counts} {k : ℕ} {i : Sensor} {x y : Digits l}

theorem mem_digitSet : x ∈ digitSet l k i ↔ ∀ a : Slot l,
    0 ≤ x a ∧ x a < 2^k ∧ (¬used i a.1 → x a = 0) := by
  rw [digitSet,Fintype.mem_piFinset]
  apply forall_congr'
  intro a
  by_cases h : used i a.1
  · simp [h]
  · simp only [h,↓reduceIte,Finset.mem_singleton,not_false_eq_true,true_implies]
    exact ⟨fun e => ⟨e.ge,e.trans_lt (by positivity),e⟩,fun h => h.2.2⟩

theorem zero_digits (l : Counts) (k : ℕ) (i : Sensor) : 0 ∈ digitSet l k i :=
  mem_digitSet.mpr fun a => ⟨le_rfl,by simp,fun _ => rfl⟩

theorem digit_abs (hx : x ∈ digitSet l k i) (a : Slot l) : |(x a : ℝ)| ≤ 2^k := by
  obtain ⟨hl,hu,_⟩ := mem_digitSet.mp hx a
  rw [abs_of_nonneg (by exact_mod_cast hl)]
  exact_mod_cast hu.le

theorem digit_sub (hx : x ∈ digitSet l k i) (hy : y ∈ digitSet l k i) (a : Slot l) :
    |x a - y a| ≤ 2^k := by
  obtain ⟨h₁,h₂,_⟩ := mem_digitSet.mp hx a
  obtain ⟨h₃,h₄,_⟩ := mem_digitSet.mp hy a
  rw [abs_le]
  omega

theorem card_digitSet (l : Counts) (k : ℕ) (i : Sensor) :
    (digitSet l k i).card = 2^(k * places l i) := by
  let f (ν : Kind) := if used i ν then Finset.Ico (0 : ℤ) (2^k) else {0}
  have hc : (Finset.Ico (0:ℤ) (2^k)).card = 2^k := by
    rw [Int.card_Ico,sub_zero,← Int.natCast_inj,Int.toNat_of_nonneg (by positivity)]
    push_cast
    rfl
  have he (ν : Kind) : (f ν).card = (2^k)^(if used i ν then 1 else 0) := by
    unfold f
    split <;> simp [hc]
  have hs : ∑ a : Slot l, (if used i a.1 then 1 else 0 : ℕ) = places l i := by
    rw [Fintype.sum_sigma,Fintype.sum_option]
    simp only [places,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      mul_one,used,↓reduceIte]
    refine congrArg (l none + ·) (Finset.sum_congr rfl fun S _ => ?_)
    by_cases h : i ∈ S.val
    · simp [h]
    · simp [h]
  rw [digitSet,Fintype.card_piFinset,pow_mul,← hs,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun a _ => he a.1

/-- Sum digit differences of a single occurrence over the three sensors. -/
def aggregate (ν : Kind) (a : Sensor → ℤ) : ℤ × ℤ :=
  match ν with
  | none => (a 0 + a 2,a 1 + a 2)
  | some _ => (a 0 + a 1 + a 2,0)

theorem aggregate_mem (ν : Kind) {a : Sensor → ℤ} (ha : ∀ i, |a i| ≤ 2^k) :
    aggregate ν a ∈ alphabet k ν := by
  have h₀ := abs_le.mp (ha 0)
  have h₁ := abs_le.mp (ha 1)
  have h₂ := abs_le.mp (ha 2)
  cases ν <;> simp only [aggregate,alphabet,square,Finset.mem_product,mem_axis,
    Finset.mem_singleton,abs_le,and_true] <;> omega

def delta (x y : Sensor → Digits l) : Coeff l :=
  fun a => aggregate a.1 fun i => x i a - y i a

theorem delta_mem {x y : Sensor → Digits l}
    (hx : ∀ i, x i ∈ digitSet l k i) (hy : ∀ i, y i ∈ digitSet l k i) (hn : delta x y ≠ 0) :
    delta x y ∈ tests l k :=
  mem_tests.mpr ⟨hn,fun a => aggregate_mem _ (fun i => digit_sub (hx i) (hy i) a)⟩

theorem delta_single (he : delta (Pi.single i x) (Pi.single i y) = 0) : x = y := by
  funext a
  have hh := congrFun he a
  obtain ⟨ν,j⟩ := a
  cases ν <;> fin_cases i <;> simp [delta,aggregate,Prod.mk_eq_zero] at hh <;>
    exact sub_eq_zero.mp hh

end ThreeSensors.Offsets
