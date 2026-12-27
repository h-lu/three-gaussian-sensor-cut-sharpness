module

public import Solution.FieldBasis

/-! A pigeonhole argument supplies a nonzero multiplier. Its rational
basis coefficients cost O(Q), while its given real value costs O(Q^(1-d)). -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

theorem close_pair {I : Type} [Fintype I] (x : I → ℝ) {A : ℝ} (hA : 0 < A)
    (hx : ∀ i, |x i| < A) {n : ℕ} (hn : 0 < n) (hc : n < Fintype.card I) :
    ∃ i j, i ≠ j ∧ |x i - x j| * n ≤ 2*A := by
  let y i := ((x i + A) * n) / (2*A)
  have hp (i) : 0 ≤ y i := by
    have ht : 0 < x i + A := by linarith [(abs_lt.mp (hx i)).1]
    unfold y
    positivity
  have hlt (i) : ⌊y i⌋₊ < n := by
    rw [Nat.floor_lt (hp i)]
    unfold y
    rw [div_lt_iff₀ (by positivity),mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right (by linarith [(abs_lt.mp (hx i)).2]) (by positivity)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨_,hlt i⟩ : Fin n)) (by simpa)
  have heq : ⌊y i⌋₊ = ⌊y j⌋₊ := congrArg Fin.val he
  have hu : |y i - y j| ≤ 1 := abs_le.mpr (by
    constructor <;> linarith [Nat.floor_le (hp i),Nat.floor_le (hp j),
      Nat.lt_floor_add_one (y i),Nat.lt_floor_add_one (y j),
      congrArg (Nat.cast : ℕ → ℝ) heq])
  have hy : y i - y j = ((x i-x j) * n) / (2*A) := by unfold y; ring
  rw [hy,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (n : ℝ)),
    abs_of_pos (by positivity : 0 < 2*A),div_le_iff₀ (by positivity),one_mul] at hu
  exact ⟨i,j,hij,hu⟩

variable (K : FieldOfData) [FiniteDimensional ℚ K]

def Short (Q : ℝ) (δ : K) : Prop := ∀ i, |((basis K).repr δ i : ℝ)| ≤ Q

theorem multiplier :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q → ∃ δ : K, δ ≠ 0 ∧ Small K δ ∧ Short K Q δ ∧
      |(δ : ℝ)| * (Q : ℝ) ^ finrank ℚ K ≤ C * Q := by
  let R := ∑ i, |(basis K i : ℝ)|
  have hR : 0 < R+1 := by unfold R; positivity
  refine ⟨2*(R+1),by positivity,fun Q hQ => ?_⟩
  let I := Deg K → Fin (Q+1)
  let u (x : I) : Deg K → ℚ := fun i => (x i).val
  let v (x : I) : K := (basis K).equivFun.symm (u x)
  have hi : Function.Injective v := by
    intro x y he
    have he' := (basis K).equivFun.symm.injective he
    exact funext fun i => Fin.ext (Nat.cast_injective (R := ℚ) (congrFun he' i))
  have hu (x : I) (i) : ((x i).val : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_lt_succ (x i).isLt
  have hb (x : I) : |(v x : ℝ)| < (R+1)*Q := by
    unfold v
    rw [Basis.equivFun_symm_apply,IntermediateField.coe_sum]
    apply lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _)
    apply lt_of_le_of_lt (b := R*Q) _ (mul_lt_mul_of_pos_right (lt_add_one _) (by positivity))
    unfold R
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [IntermediateField.coe_smul,Rat.smul_def,abs_mul,mul_comm]
    simp only [u,Rat.cast_natCast,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hu x i) (abs_nonneg _)
  have hcard : Q ^ finrank ℚ K < Fintype.card I := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) finrank_pos.ne'
  obtain ⟨x,y,hxy,he⟩ := close_pair (fun x : I => (v x : ℝ)) (by positivity) hb
    (by positivity) hcard
  have heq (i) : (basis K).repr (v x-v y) i = (u x i - u y i) := by
    change (basis K).equivFun (v x-v y) i = _
    simp only [map_sub,v,LinearEquiv.apply_symm_apply,Pi.sub_apply]
  refine ⟨v x-v y,sub_ne_zero.mpr (hi.ne hxy),fun i => ?_,fun i => ?_,?_⟩
  · exact ⟨(x i).val - ((y i).val : ℤ),by rw [heq]; simp [u]⟩
  · rw [heq]
    simp only [u,Rat.cast_natCast,Rat.cast_sub]
    apply abs_le.mpr
    have hx := Nat.cast_nonneg (α := ℝ) (x i).val
    have hy := Nat.cast_nonneg (α := ℝ) (y i).val
    constructor <;> linarith [hu x i,hu y i]
  · simpa [mul_assoc] using he

end ThreeSensors.FieldCode
