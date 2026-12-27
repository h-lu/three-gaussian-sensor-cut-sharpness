module

public import Solution.SmallMultiplier

/-! Testing a rounded coordinate by all rational linear forms arising
from multiplication. The error is linear in the test element. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

variable {K : FieldOfData}

def defect (z : K) (v : ℝ) : K →ₗ[ℚ] ℝ where
  toFun c := (τ K (c*z) : ℝ) - (c : ℝ) * v
  map_add' c d := by simp [add_mul]; ring
  map_smul' r c := by
    rw [smul_mul_assoc,map_smul,IntermediateField.coe_smul]
    simp only [Rat.smul_def,Rat.cast_mul,Rat.cast_id,RingHom.id_apply]
    ring

theorem defect_apply (c z : K) (v : ℝ) :
    defect z v c = (τ K (c*z) : ℝ) - (c : ℝ) * v := rfl

variable [FiniteDimensional ℚ K]

def Close (z : K) (v : ℝ) : Prop := ∀ i, |defect z v (basis K i)| ≤ 2

def weight (c : K) : ℝ := ∑ i, |((basis K).repr c i : ℝ)| * 2

theorem close_bound {z : K} {v : ℝ} (h : Close z v) (c : K) :
    |defect z v c| ≤ weight c := by
  unfold weight
  conv_lhs => rw [← (basis K).sum_repr c,map_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,Rat.smul_def,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem short_bound (f : K →ₗ[ℚ] ℝ) {δ : K} {Q : ℝ} (h : Short K Q δ) (c : K) :
    |f (c*δ)| ≤ Q * ∑ i, |f (c * basis K i)| := by
  conv_lhs => rw [← (basis K).sum_repr δ,Finset.mul_sum,map_sum]
  rw [Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [mul_smul_comm,map_smul,Rat.smul_def,abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

variable (K)

def digits (v : ℝ) : Deg K → ℤ := fun i => ⌊(basis K i : ℝ) * v⌋

def rounded (v : ℝ) : K := (dual K).symm fun i => ((digits K v i : ℤ) : ℚ)

theorem rounded_digits (v : ℝ) : dual K (rounded K v) = fun i => (digits K v i : ℚ) :=
  (dual K).apply_symm_apply _

theorem rounded_integral (v : ℝ) : Integral K (rounded K v) :=
  fun i => ⟨digits K v i,(congrFun (rounded_digits K v) i).symm⟩

theorem rounded_bound (v : ℝ) (i : Deg K) :
    |defect (rounded K v) v (basis K i)| ≤ 1 := by
  change |(dual K (rounded K v) i : ℝ) - _| ≤ _
  rw [rounded_digits]
  unfold digits
  push_cast
  apply abs_le.mpr
  have h1 := Int.floor_le ((basis K i : ℝ) * v)
  have h2 := Int.lt_floor_add_one ((basis K i : ℝ) * v)
  constructor <;> linarith

theorem rounded_sub (v w : ℝ) :
    Close (rounded K v - rounded K w) (v-w) := by
  intro i
  have he (c : K) : defect (rounded K v - rounded K w) (v-w) c =
      defect (rounded K v) v c - defect (rounded K w) w c := by
    simp only [defect_apply,mul_sub,map_sub,Rat.cast_sub]
    ring
  rw [he]
  exact (abs_sub _ _).trans ((add_le_add (rounded_bound K v i)
    (rounded_bound K w i)).trans_eq (by norm_num))

end ThreeSensors.FieldCode
