module

public import Solution.Cover
public import Solution.Mesh

/-! Integer coordinates and a finite prefix label for a translate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace ThreeSensors.Quantize

abbrev IntegerPoint (m : ℕ) := Fin m → ℤ
variable {m n : ℕ} {x y : Coords m}

def round (x : Coords m) : IntegerPoint m := fun i => ⌊x i⌋
def real (v : IntegerPoint m) : Coords m := fun i => v i
def frac (x : Coords m) : Coords m := x - real (round x)
def fine (n : ℕ) (x : Coords m) := (2 : ℝ)^n • frac x

@[fun_prop] theorem round_measurable : Measurable (round (m := m)) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).floor

@[fun_prop] theorem fine_measurable (n : ℕ) : Measurable (fine (m := m) n) :=
  by
    unfold fine frac
    have hr : Measurable (real (m := m)) := measurable_of_countable _
    fun_prop

theorem norm_frac (x : Coords m) : ‖frac x‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  change ‖x i - (⌊x i⌋ : ℝ)‖ ≤ 1
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (x i)]

theorem round_box (h : ‖x‖ ≤ 2^n) : round x ∈ box m n := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hx : |x i| ≤ 2^n := (norm_le_pi_norm _ i).trans h
  rw [Finset.mem_Icc,round,Int.le_floor,Int.floor_le_iff]
  push_cast
  exact ⟨(abs_le.mp hx).1,(abs_le.mp hx).2.trans_lt (lt_add_one _)⟩

theorem fine_box (n : ℕ) (x : Coords m) : round (fine n x) ∈ box m n := by
  apply round_box
  rw [fine,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (norm_frac x)

theorem coarse_box (x : Coords m) : round x ∈ box m ⌈‖x‖⌉₊ :=
  round_box ((Nat.le_ceil _).trans
    (by exact_mod_cast (Nat.lt_two_pow_self (n := ⌈‖x‖⌉₊)).le))

theorem box_sub {x y : IntegerPoint m} (hx : x ∈ box m n) (hy : y ∈ box m n) :
    x-y ∈ box m (n+1) := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hx' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
  have hy' := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
  rw [Pi.sub_apply,pow_succ]
  omega

theorem zero_box (m n : ℕ) : (0 : IntegerPoint m) ∈ box m n := by
  have hz : round (0 : Coords m) = 0 := by funext i; simp [round]
  exact hz ▸ round_box (x := (0 : Coords m)) (n := n) (by simp)

theorem round_error (x y : Coords m) :
    ‖x - y - real (round x - round y)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  simp only [Pi.sub_apply,real,round,Int.cast_sub,Real.norm_eq_abs,abs_le]
  constructor <;> linarith [Int.floor_le (x i),Int.floor_le (y i),
    Int.lt_floor_add_one (x i),Int.lt_floor_add_one (y i)]

theorem round_close (h : round x = round y) : ‖x-y‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => floor_close (congrFun h i)

theorem same_translate {z w : Coords m} {t : IntegerPoint m}
    (he : round x = round y) (hx : round (fine n x) = t + round z)
    (hy : round (fine n y) = t + round w) :
    ‖(2 : ℝ)^n • (x-y) - (z-w)‖ ≤ 2 := by
  have h₁ := round_error (fine n x) (fine n y)
  rw [hx,hy,add_sub_add_left_eq_sub] at h₁
  have he' : fine n x - fine n y = (2:ℝ)^n • (x-y) := by
    rw [fine,fine,← smul_sub,frac,frac,he,sub_sub_sub_cancel_right]
  rw [he'] at h₁
  have h₂ := norm_sub_le_of_le h₁ (round_error z w)
  rw [sub_sub_sub_cancel_right] at h₂
  exact h₂.trans_eq (by norm_num)

end ThreeSensors.Quantize
