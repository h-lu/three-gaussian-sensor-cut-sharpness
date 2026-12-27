module

public import Solution.EntropyTriangle

/-! Changing an integer coefficient. The estimate here needs only a finite
constant for each fixed coefficient and uses successive addition. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FD.Draw
variable {E : Type} [AddCommGroup E] [Module ℝ E]

def defect (X : Draw E) := (X.plus X.neg).ent - X.ent

def scale (X : Draw E) (a : ℝ) := X.map (fun x => a • x)

variable (X : Draw E)
omit [Module ℝ E] in
theorem defect_nonneg : 0 ≤ X.defect := sub_nonneg.mpr (le_plus X X.neg)

omit [Module ℝ E] in
theorem neg_neg : X.neg.neg = X := by
  cases X
  simp [neg,map]

theorem scale_neg (a : ℝ) : X.scale (-a) = (X.scale a).neg := by
  cases X
  simp [scale,neg,map,neg_smul]

theorem scale_mul (a b : ℝ) : (X.scale a).scale b = X.scale (b * a) := by
  cases X
  simp [scale,map,mul_smul]

theorem scale_one : X.scale 1 = X := by
  cases X
  simp [scale,map]

theorem ent_scale {a : ℝ} (ha : a ≠ 0) : (X.scale a).ent = X.ent :=
  X.ent_map_of_injective (smul_right_injective E ha)

theorem scale_sum (Y : Draw E) {a : ℝ} (ha : a ≠ 0) :
    ((X.scale a).plus (Y.scale a)).ent = (X.plus Y).ent := by
  rw [← (X.plus Y).ent_scale ha]
  exact ent_congr (Equiv.refl (X.I × Y.I)) (fun _ => (smul_add _ _ _).symm)
    (fun _ _ => Iff.rfl)

theorem scale_diff (Y : Draw E) {a : ℝ} (ha : a ≠ 0) :
    ((X.scale a).plus (Y.scale a).neg).ent = (X.plus Y.neg).ent := by
  rw [show (Y.scale a).neg = Y.neg.scale a by cases Y; simp [scale,map,neg,smul_neg]]
  exact scale_sum X Y.neg ha

theorem step (a : ℝ) :
    ((X.scale (a+1)).plus X.neg).ent ≤ ((X.scale a).plus X.neg).ent + 2 * X.defect := by
  have ht := retain (X.prod X) X (fun w => a • w.1 + -w.2) (fun w => w.1)
  rw [plus_prod_fst X X X.neg (fun x => x)] at ht
  have he : ((X.prod X).map (fun w => a • w.1 + -w.2 + w.1)).ent =
      ((X.scale (a+1)).plus X.neg).ent := by
    refine ent_congr (Equiv.refl (X.I × X.I)) ?_ (fun _ _ => Iff.rfl)
    intro i
    change a • X.val i.1 + -X.val i.2 + X.val i.1 = (a+1) • X.val i.1 + -X.val i.2
    rw [add_smul,one_smul,add_right_comm]
  rw [he] at ht
  change _ ≤ (((X.scale a).plus X.neg).plus X).ent + (X.plus X.neg).ent at ht
  have hs := diminish (X.scale a) X.neg X
  rw [ent_neg,plus_comm X.neg X] at hs
  unfold defect
  linarith

theorem nat_change (n : ℕ) :
    ((X.scale n).plus X.neg).ent ≤ X.ent + 2 * n * X.defect := by
  induction n with
  | zero =>
    have ht := h_snd X.neg.val X.lab X.lab
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero]
    rw [← ent_neg X] -- restore the right side via the second-coordinate entropy
    exact le_of_eq (Eq.trans (ent_congr (Y := (X.prod X).map (fun p => -p.2))
      (Equiv.refl (X.I × X.I)) (fun p => by change (0:ℝ) • X.val p.1 + -X.val p.2 = -X.val p.2; rw [zero_smul,zero_add])
      (fun _ _ => Iff.rfl)) ht)
  | succ n =>
    rw [Nat.cast_succ]
    linarith [X.step n]

theorem int_change (n : ℤ) :
    ((X.scale n).plus X.neg).ent ≤ X.ent + (2 * n.natAbs + 1) * X.defect := by
  cases n with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast,Int.cast_natCast,Int.natAbs_natCast]
    linarith [X.nat_change n,X.defect_nonneg]
  | negSucc n =>
    rw [Int.cast_negSucc,scale_neg,neg_both]
    have ht := reflect (X.scale (n+1 : ℕ)) X.neg
    rw [neg_neg,ent_neg,plus_comm X.neg X] at ht
    change _ ≤ X.ent + (2 * ((n+1 : ℕ) : ℝ) + 1) * X.defect
    linarith [X.nat_change (n+1),show (X.plus X.neg).ent = X.ent + X.defect
      by unfold defect; ring]

end ThreeSensors.FD.Draw
