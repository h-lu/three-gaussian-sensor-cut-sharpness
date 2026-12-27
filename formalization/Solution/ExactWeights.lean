module

public import Solution.Exact
public import Solution.DegreeBasis

/-! Clearing all eight weight denominators simultaneously. The budget
itself may be real. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

def RatVal (x : ℝ) : Prop := ∃ r : ℚ, (r : ℝ) = x

theorem scale_nat {I : Type} [Fintype I] (f : I → ℝ) (hf : 0 ≤ f)
    (hr : ∀ i, RatVal (f i)) :
    ∃ l : ℕ, 0 < l ∧ ∃ n : I → ℕ, ∀ i, (n i : ℝ) = l * f i := by
  choose r h using hr
  obtain ⟨l,hl,z,hz⟩ := common_denominator r
  have he (i) : (z i : ℝ) = l * f i := by
    rw [← h i]
    exact_mod_cast hz i
  refine ⟨l,hl,fun i => (z i).toNat,fun i => ?_⟩
  have hp : 0 ≤ z i := by
    have hh : 0 ≤ (z i : ℝ) := (mul_nonneg (Nat.cast_nonneg _) (hf i)).trans_eq (he i).symm
    exact_mod_cast hh
  rw [← he i]
  exact_mod_cast Int.toNat_of_nonneg hp

variable {K : FieldOfData} {M : Model} {N : Counts} {l : ℕ}
  {a : Triple} {z : Block → ℝ} {s : ℝ}

theorem scaled_counts (h : M.Admissible z s) (hz : ∀ S, RatVal (z S)) (hs : RatVal s)
    (K : FieldOfData) :
    ∃ l : ℕ, 0 < l ∧ ∃ N : Counts,
      (∀ S, (N.n S : ℝ) = l * (finrank ℚ K : ℝ) * z S) ∧
      (N.t : ℝ) = l * (finrank ℚ K : ℝ) * s := by
  let f : Option Block → ℝ := (Option.elim · s z)
  obtain ⟨l,hl,n,hn⟩ := scale_nat f (by rintro (_|S); exact h.star; exact h.ordinary S)
    (by rintro (_|S); exact hs; exact hz S)
  let d := finrank ℚ K
  refine ⟨l,hl,⟨fun S => n (some S) * d,n none * d⟩,fun S => ?_,?_⟩
  · change ((n (some S) * d : ℕ) : ℝ) = _
    rw [Nat.cast_mul,hn]
    change l * z S * d = l * (d : ℝ) * z S
    ring
  · change ((n none * d : ℕ) : ℝ) = _
    rw [Nat.cast_mul,hn]
    change l * s * d = l * (d : ℝ) * s
    ring

theorem capacity (h : M.Admissible z s)
    (hn : ∀ S, (N.n S : ℝ) = l * (finrank ℚ K : ℝ) * z S)
    (ht : (N.t : ℝ) = l * (finrank ℚ K : ℝ) * s) : Capacity M K l N := by
  intro J E
  let d := (l : ℝ) * finrank ℚ K
  have he : ((∑ S ∈ J, N.n S) : ℝ) + N.t * (finrank ℚ E : ℝ) ≤ d * M.quotientRank J E := by
    simp only [hn,ht,← Finset.mul_sum]
    unfold d
    linarith only [mul_le_mul_of_nonneg_left (h.rank J E)
      (by positivity : 0 ≤ (l : ℝ) * finrank ℚ K)]
  unfold d at he
  exact_mod_cast he

theorem allocation (ha : M.Demand a z s)
    (hn : ∀ S, (N.n S : ℝ) = l * (finrank ℚ K : ℝ) * z S)
    (ht : (N.t : ℝ) = l * (finrank ℚ K : ℝ) * s) : Allocation M K l N a := by
  intro i
  rw [N.dim_local]
  simp only [Nat.cast_add,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,hn,ht]
  have hh := mul_le_mul_of_nonneg_left (ha i) (by positivity : 0 ≤ (l : ℝ) * finrank ℚ K)
  simp only [incident,mul_add,Finset.mul_sum,mul_ite,mul_zero] at hh
  linarith only [hh]

theorem Defined.of_rational [FiniteDimensional ℚ K] (hg : Defined M K)
    (h : M.Admissible z s) (ha : M.Demand a z s) (hz : ∀ S, RatVal (z S)) (hs : RatVal s) :
    ∃ m : ℕ, 0 < m ∧ Nonempty (Exact M K m a) := by
  obtain ⟨l,hl,N,hn,ht⟩ := scaled_counts h hz hs K
  exact hg.exact_code hl (capacity h hn ht) (allocation ha hn ht)

end ThreeSensors.FieldCode
