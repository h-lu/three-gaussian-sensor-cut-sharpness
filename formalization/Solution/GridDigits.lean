module

public import Solution.DegreeBasis
public import Solution.Mesh

/-! A finite scalar alphabet with controlled cardinality for every listed
linear combination, including the differences needed in separation. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Degrees

def Covers (S : Finset ℝ) (D : ℕ) (A B : Finset ℝ) : Prop :=
  ∀ t : ℕ, t ≤ D → ∀ (c : Fin t → ℝ), (∀ i, c i ∈ S) →
    ∀ (x : Fin t → ℝ), (∀ i, x i ∈ A) → ∑ i, c i * x i ∈ B

namespace Frame
variable {S : Finset ℝ} {d e t D k : ℕ} (F : Frame S d e)

def digit (F : Frame S d e) (x : Mesh d (2^k)) : ℝ :=
  ∑ i, ((x i).val : ℝ) * F.u i

theorem digit_injective (k : ℕ) : Function.Injective (F.digit (k := k)) := by
  intro x y he
  let g (i : Fin d) : ℚ := (x i).val - (y i).val
  have hh : ∑ i, g i • F.u i = 0 := by
    simp only [g,Rat.smul_def,Rat.cast_sub,Rat.cast_natCast,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  funext i
  have ht := Fintype.linearIndependent_iff.mp F.independent g hh i
  exact Fin.ext (by exact_mod_cast sub_eq_zero.mp ht)

open Classical in
def alphabet (k : ℕ) := Finset.univ.image (F.digit (k := k))

theorem card_alphabet (k : ℕ) : (F.alphabet k).card = 2^(k*d) := by
  classical
  rw [alphabet,Finset.card_image_of_injective _ (F.digit_injective k),Finset.card_univ,
    card_mesh,pow_mul]

def box (D k : ℕ) := Finset.Icc (-(D*d*F.B*(2:ℤ)^k)) (D*d*F.B*2^k)

def value (z : Fin e → ℤ) : ℝ := ∑ j, (z j : ℝ) * F.v j

open Classical in
def outputs (D k : ℕ) := (Fintype.piFinset (fun _ : Fin e => F.box D k)).image F.value

def coeff (c : Fin t → S) (x : Fin t → Mesh d (2^k)) (j : Fin e) : ℤ :=
  ∑ a, ∑ i, ((x a i).val : ℤ) * F.z (c a) i j

theorem coeff_le (ht : t ≤ D) (c : Fin t → S) (x : Fin t → Mesh d (2^k)) (j : Fin e) :
    F.coeff c x j ∈ F.box D k := by
  rw [box,Finset.mem_Icc,← abs_le]
  calc
    _ ≤ ∑ _a : Fin t, ∑ _i : Fin d, (2:ℤ)^k * F.B := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_))
      rw [abs_mul,Int.abs_natCast]
      exact mul_le_mul (by exact_mod_cast (x a i).isLt.le) (F.bound _ _ _) (abs_nonneg _)
        (by positivity)
    _ = (t:ℤ)*d*F.B*2^k := by simp; ring
    _ ≤ _ := by gcongr

theorem combine (c : Fin t → S) (x : Fin t → Mesh d (2^k)) :
    ∑ a, (c a).val * F.digit (x a) = F.value (F.coeff c x) := by
  unfold value coeff digit
  simp only [Finset.mul_sum,Int.cast_sum,Int.cast_mul,Int.cast_natCast,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin e))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := Fin e))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, F.action,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)

theorem covers (D k : ℕ) : Covers S D (F.alphabet k) (F.outputs D k) := by
  classical
  intro t ht c hc x hx
  let c' i : S := ⟨c i,hc i⟩
  choose z _ hz using fun i => Finset.mem_image.mp (show x i ∈ F.alphabet k from hx i)
  have he : x = fun i => F.digit (z i) := funext fun i => (hz i).symm
  rw [he]
  exact Finset.mem_image.mpr ⟨_,Fintype.mem_piFinset.mpr (F.coeff_le ht c' z),
    (F.combine c' z).symm⟩

theorem card_outputs (D : ℕ) :
    ∃ c : ℕ, ∀ k, (F.outputs D k).card ≤ 2^((k+c)*e) := by
  classical
  let C := D*d*F.B
  let c := 2*C+1
  refine ⟨c,fun k => ?_⟩
  unfold outputs
  apply Finset.card_image_le.trans
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]
  apply Nat.pow_le_pow_left
  rw [box,Int.card_Icc,Int.toNat_le,pow_add]
  have h : (2*C+1 : ℕ) ≤ 2^c := (Nat.lt_two_pow_self (n := c)).le
  have hh : ((2:ℤ)*C+1)*2^k ≤ 2^c * 2^k := by
    exact_mod_cast Nat.mul_le_mul_right (2^k) h
  push_cast
  unfold C at hh
  push_cast at hh
  linarith [show (1 : ℤ) ≤ 2^k from one_le_pow₀ (by norm_num)]

end Frame
end ThreeSensors.Degrees
