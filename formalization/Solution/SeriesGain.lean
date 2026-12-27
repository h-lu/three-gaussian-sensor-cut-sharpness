module

public import Solution.Series

/-! Diminishing gains and information inequalities for sums. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp.Series
variable {s : World} {E F : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] (X Y Z : Series s E)

theorem plus_comm : (X.plus Y).ent = (Y.plus X).ent :=
  (X.plus Y).val.eq (Y.plus X).val (fun i ω => (X.draw i ω).plus_comm (Y.draw i ω))

theorem plus_assoc : ((X.plus Y).plus Z).ent = (X.plus (Y.plus Z)).ent :=
  ((X.plus Y).plus Z).val.eq (X.plus (Y.plus Z)).val
    (fun i ω => (X.draw i ω).plus_assoc (Y.draw i ω) (Z.draw i ω))

theorem plus_swap : ((X.plus Y).plus Z).ent = ((X.plus Z).plus Y).ent :=
  ((X.plus Y).plus Z).val.eq ((X.plus Z).plus Y).val
    (fun i ω => (X.draw i ω).plus_swap (Y.draw i ω) (Z.draw i ω))

theorem plus_le : (X.plus Y).ent ≤ X.ent + Y.ent :=
  (X.plus Y).val.le (X.val.add Y.val) (fun i ω => (X.draw i ω).plus_le (Y.draw i ω))

theorem le_plus : X.ent ≤ (X.plus Y).ent :=
  X.val.le (X.plus Y).val (fun i ω => (X.draw i ω).le_plus (Y.draw i ω))

theorem le_plus' : Y.ent ≤ (X.plus Y).ent := (Y.le_plus X).trans_eq (Y.plus_comm X)

theorem ent_neg : X.neg.ent = X.ent :=
  X.neg.val.eq X.val (fun i ω => (X.draw i ω).ent_neg)

theorem neg_both : (X.neg.plus Y.neg).ent = (X.plus Y).ent :=
  (X.neg.plus Y.neg).val.eq (X.plus Y).val (fun i ω => (X.draw i ω).neg_both (Y.draw i ω))

theorem sub_swap : (X.plus Y.neg).ent = (Y.plus X.neg).ent :=
  (X.plus Y.neg).val.eq (Y.plus X.neg).val (fun i ω => (X.draw i ω).sub_swap (Y.draw i ω))

theorem diminish :
    ((X.plus Y).plus Z).ent + Y.ent ≤ (X.plus Y).ent + (Y.plus Z).ent :=
  (((X.plus Y).plus Z).val.add Y.val).le ((X.plus Y).val.add (Y.plus Z).val)
    (fun i ω => (X.draw i ω).diminish (Y.draw i ω) (Z.draw i ω))

theorem map_gain (f : E →ₗ[ℝ] F) :
    ((X.map f).plus (Y.map f)).ent - (Y.map f).ent ≤ (X.plus Y).ent - Y.ent :=
  (((X.map f).plus (Y.map f)).val.sub (Y.map f).val).le ((X.plus Y).val.sub Y.val)
    (fun i ω => (X.draw i ω).map_gain (Y.draw i ω) f (map_add f))

theorem triangle :
    (X.plus Y.neg).ent + Z.ent ≤ (X.plus Z).ent + (Y.plus Z).ent :=
  ((X.plus Y.neg).val.add Z.val).le ((X.plus Z).val.add (Y.plus Z).val)
    (fun i ω => (X.draw i ω).triangle (Y.draw i ω) (Z.draw i ω))

theorem rational_change (r : ℚ) :
    (X.plus (Y.scale r)).ent ≤
      (X.plus Y).ent + FD.Draw.charge r * (2 * (X.plus Y).ent - X.ent - Y.ent) :=
  (X.plus (Y.scale r)).val.le
    ((X.plus Y).val.add (((((X.plus Y).val.mul 2).sub X.val).sub Y.val).mul (FD.Draw.charge r)))
    (fun i ω => (X.draw i ω).rational_change (Y.draw i ω) r)

theorem scale_eq {t : ℝ} (ht : t ≠ 0) : (X.scale t).ent = X.ent :=
  (X.scale t).val.eq X.val (fun i ω => (X.draw i ω).ent_scale ht)

theorem plus_tagged (L : Label X.sample) (h : L ≤ X.lab) :
    ((X.tagged L).plus Y).ent ≤ (X.plus Y).ent :=
  Label.h_mono (X.plus Y).value (show L.prod Y.lab ≤ X.lab.prod Y.lab from
    fun i ω _ _ e => ⟨h i ω e.1,e.2⟩)

theorem plus_map_left (T : Series s F) (f : E →ₗ[ℝ] E) :
    (((X.prod T).map (f.comp (LinearMap.fst _ _ _))).plus Z).ent =
      ((X.map f).plus Z).ent :=
  (((X.prod T).map (f.comp (LinearMap.fst _ _ _))).plus Z).val.eq ((X.map f).plus Z).val
    (fun i ω => (X.draw i ω).plus_prod_fst (T.draw i ω) (Z.draw i ω) f)

end ThreeSensors.Asymp.Series
