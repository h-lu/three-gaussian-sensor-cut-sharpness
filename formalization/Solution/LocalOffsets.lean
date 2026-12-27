module

public import Solution.Digits
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! The local offset sums and their exact identity before any rounding. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Offsets

def offer (M : Model) (ν : Kind) (i : Sensor) : Pair M →ₗ[ℝ] M.EquationSpace :=
  let f := LinearMap.fst ℝ M.EquationSpace M.EquationSpace
  let g := LinearMap.snd ℝ M.EquationSpace M.EquationSpace
  match ν with
  | none => ![f,g,f+g] i
  | some _ => f

theorem offer_mem {M : Model} {ν : Kind} {i : Sensor} {p : Pair M}
    (h : p ∈ supply M ν) (hu : used i ν) : offer M ν i p ∈ M.U i := by
  cases ν with
  | none =>
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  | some S => exact M.common_le S hu h.1

theorem sum_offer (M : Model) (ν : Kind) (p : Pair M) (x : Sensor → ℤ) :
    (∑ i, (x i : ℝ) • offer M ν i p) = combine (aggregate ν x) p := by
  rw [Fin.sum_univ_three,combine_apply]
  cases ν <;> simp [aggregate,offer] <;> module

namespace Family
variable {M : Model} {d e : ℕ} (F : Family M d) {l : Counts} {k : ℕ}
  {π : M.EquationSpace →ₗ[ℝ] Coords e} {g : Slot l → Coords d} {R : ℝ}

def give (ν : Kind) (i : Sensor) := (offer M ν i).comp (F.gen ν)

def output (g : Slot l → Coords d) (i : Sensor) (x : Digits l) :=
  ∑ a, (x a : ℝ) • F.give a.1 i (g a)

theorem output_mem {i : Sensor} {x : Digits l} (hx : x ∈ digitSet l k i) :
    F.output g i x ∈ M.U i := by
  apply Submodule.sum_mem
  intro a _
  by_cases hu : used i a.1
  · have hm : F.gen a.1 (g a) ∈ supply M a.1 := by
      rw [← F.range]
      exact LinearMap.mem_range_self _ _
    exact (M.U i).smul_mem _ (offer_mem hm hu)
  · rw [(mem_digitSet.mp hx a).2.2 hu,Int.cast_zero,zero_smul]
    exact zero_mem _

theorem output_zero (g : Slot l → Coords d) (i : Sensor) : F.output g i 0 = 0 := by
  simp [output]

theorem sum_output (g : Slot l → Coords d) (x y : Sensor → Digits l) :
    (∑ i, (F.output g i (x i) - F.output g i (y i))) =
      ∑ a, F.agg (delta x y) a (g a) := by
  simp only [output,← Finset.sum_sub_distrib,← sub_smul,← Int.cast_sub]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => sum_offer M a.1 (F.gen a.1 (g a)) (fun i => x i a - y i a)

variable {F}
theorem Separated.cancel (hs : F.Separated π k R g) {x y : Sensor → Digits l}
    (hx : ∀ i, x i ∈ digitSet l k i) (hy : ∀ i, y i ∈ digitSet l k i)
    (h : ‖π (∑ i, (F.output g i (x i) - F.output g i (y i)))‖ ≤ R) : delta x y = 0 := by
  rw [sum_output] at h
  exact by_contra fun hn => h.not_gt (hs _ (delta_mem hx hy hn))

theorem Separated.exact_sum (hs : F.Separated π k R g) {x y : Sensor → Digits l}
    (hx : ∀ i, x i ∈ digitSet l k i) (hy : ∀ i, y i ∈ digitSet l k i)
    (h : ‖π (∑ i, (F.output g i (x i) - F.output g i (y i)))‖ ≤ R) :
    (∑ i, (F.output g i (x i) - F.output g i (y i))) = 0 := by
  rw [sum_output,hs.cancel hx hy h]
  simp [agg]

theorem single_mem {i : Sensor} {x : Digits l} (hx : x ∈ digitSet l k i) :
    ∀ j, (Pi.single i x : Sensor → Digits l) j ∈ digitSet l k j := by
  intro j
  by_cases h : j = i
  · subst j; simpa
  · rw [Pi.single_eq_of_ne h]
    exact zero_digits _ _ _

theorem Separated.local_inj (hs : F.Separated π k R g) {i : Sensor} {x y : Digits l}
    (hx : x ∈ digitSet l k i) (hy : y ∈ digitSet l k i)
    (h : ‖π (F.output g i x - F.output g i y)‖ ≤ R) : x = y := by
  apply delta_single (i := i)
  apply hs.cancel (single_mem hx) (single_mem hy)
  rw [Finset.sum_eq_single i]
  · simpa using h
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hj,output_zero,sub_self]
  · simp

end Family
end ThreeSensors.Offsets
