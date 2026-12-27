module

public import Solution.IntegerChange

/-! A precision-independent bound for a change by a rational coefficient. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FD.Draw

def charge (r : ℚ) : ℝ := 2 * r.num.natAbs + 1 + 2 * r.den

theorem charge_nonneg (r : ℚ) : 0 ≤ charge r := by unfold charge; positivity

variable {E : Type} [AddCommGroup E] [Module ℝ E] (X Y : Draw E)

theorem rat_defect (r : ℚ) :
    (Y.plus (Y.scale r).neg).ent ≤ Y.ent + charge r * Y.defect := by
  have hd : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_ne_zero
  have he : (r.den : ℝ) * r = r.num := by
    rw [Rat.cast_def,mul_div_cancel₀ _ hd]
  rw [← scale_diff Y (Y.scale r) hd,scale_mul,he]
  have hh := diff_triangle (Y.scale r.den) (Y.scale r.num) Y
  rw [sub_swap Y (Y.scale r.num)] at hh
  unfold charge
  linarith [Y.nat_change r.den,Y.int_change r.num]

omit [Module ℝ E] in
theorem defect_bound : Y.defect ≤ 2 * (X.plus Y).ent - X.ent - Y.ent := by
  have ht := triangle Y Y X
  rw [plus_comm Y X] at ht
  unfold defect
  linarith

theorem rational_change (r : ℚ) :
    (X.plus (Y.scale r)).ent ≤
      (X.plus Y).ent + charge r * (2 * (X.plus Y).ent - X.ent - Y.ent) := by
  have hh := triangle X (Y.scale r).neg Y
  rw [neg_neg,plus_comm (Y.scale r).neg Y] at hh
  linarith [Y.rat_defect r,
    mul_le_mul_of_nonneg_left (defect_bound X Y) (charge_nonneg r)]

end ThreeSensors.FD.Draw
