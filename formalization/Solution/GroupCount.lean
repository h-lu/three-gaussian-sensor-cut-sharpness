module

public import Solution.Coefficients

/-! Count the forbidden lists before lifting them to real vectors. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Offsets

variable {l : Counts} {k : ℕ} {w : Coeff l}

def refined (k : ℕ) (J : Finset Block) (E : Plane) : Kind → Finset (ℤ × ℤ)
  | none => onPlane k E
  | some S => if S ∈ J then alphabet k (some S) else {0}

def exponent (J : Finset Block) (E : Plane) : Kind → ℕ
  | none => finrank ℚ E
  | some S => if S ∈ J then 1 else 0

def weight (l : Counts) (J : Finset Block) (E : Plane) : ℕ :=
  finrank ℚ E * l none + ∑ S ∈ J, l (some S)

theorem card_refined (k : ℕ) (J : Finset Block) (E : Plane) (ν : Kind) :
    (refined k J E ν).card ≤ (2^(k+3))^(exponent J E ν) := by
  cases ν with
  | none => exact card_onPlane _ _
  | some S =>
    by_cases h : S ∈ J
    · simpa [refined,exponent,h,alphabet] using card_axis k
    · simp [refined,exponent,h]

theorem mem_active {S : Block} :
    S ∈ active w ↔ ∃ j, (w ⟨some S,j⟩).1 ≠ 0 := by simp [active]

theorem mem_refined (h : w ∈ tests l k) (i : Slot l) :
    w i ∈ refined k (active w) (spanPairs w) i.1 := by
  have hi := (mem_tests.mp h).2 i
  obtain ⟨_|S,j⟩ := i
  · exact mem_onPlane.mpr ⟨hi,Submodule.subset_span ⟨j,rfl⟩⟩
  · simp only [refined]
    split
    · exact hi
    · apply Finset.mem_singleton.mpr
      have h₁ : (w ⟨some S,j⟩).1 = 0 :=
        by_contra fun he => ‹S ∉ active w› (mem_active.mpr ⟨j,he⟩)
      exact Prod.ext h₁ (Finset.mem_singleton.mp (Finset.mem_product.mp hi).2)

theorem weight_sum (l : Counts) (J : Finset Block) (E : Plane) :
    ∑ i : Slot l, exponent J E i.1 = weight l J E := by
  rw [Fintype.sum_sigma,Fintype.sum_option]
  simp only [exponent,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
    mul_ite,mul_one,mul_zero,weight,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,mul_comm (l none)]

theorem group_count [DecidableEq Plane] (l : Counts) (k : ℕ) (J : Finset Block) (E : Plane) :
    ((tests l k).filter fun w => groupOf w = (J,E)).card ≤ (2^(k+3))^(weight l J E) := by
  let s := Fintype.piFinset (fun i : Slot l => refined k J E i.1)
  have h : ((tests l k).filter fun w => groupOf w = (J,E)) ⊆ s := by
    intro w hw
    obtain ⟨hw₁,he⟩ := Finset.mem_filter.mp hw
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Fintype.mem_piFinset.mpr (mem_refined hw₁)
  apply (Finset.card_le_card h).trans
  rw [Fintype.card_piFinset,← weight_sum,← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun _ _ => card_refined _ _ _ _

theorem weight_pos (h : w ∈ tests l k) : 0 < weight l (active w) (spanPairs w) := by
  rw [← weight_sum]
  obtain ⟨hn,ha⟩ := mem_tests.mp h
  obtain ⟨⟨ν,j⟩,hj⟩ := Function.ne_iff.mp hn
  apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun i : Slot l =>
    exponent (active w) (spanPairs w) i.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨ν,j⟩))
  cases ν with
  | none =>
    change 0 < finrank ℚ (spanPairs w)
    apply Nat.pos_of_ne_zero
    intro he
    have he' := Submodule.span_eq_bot.mp (Submodule.finrank_eq_zero.mp he) _
      (Set.mem_range_self j)
    exact hj (rat_inj (he'.trans rat_zero.symm))
  | some S =>
    have hs : S ∈ active w := mem_active.mpr ⟨j,fun he => hj (Prod.ext he
      (Finset.mem_singleton.mp (Finset.mem_product.mp (ha ⟨some S,j⟩)).2))⟩
    simp [exponent,hs]

end ThreeSensors.Offsets
