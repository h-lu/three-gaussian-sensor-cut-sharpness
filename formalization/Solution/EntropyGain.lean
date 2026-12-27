module

public import Solution.Draw

/-! Information gain on addition of an independent draw. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FD
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem h_square {P Q L : Setoid I} (hp : P ≤ L) (hq : Q ≤ L)
    (he : H (P ⊓ Q) + H L = H P + H Q) (T : Setoid I) :
    h T L + h T (P ⊓ Q) ≤ h T P + h T Q := by
  have hh := h_mono P (show T ⊓ Q ≤ T ⊓ L from inf_le_inf_left T hq)
  unfold h at *
  rw [inf_left_comm P T Q,inf_left_comm P T L,inf_eq_left.mpr hp] at hh
  linarith

theorem h_prod_square {P L : Setoid I} {Q K : Setoid J} (hp : P ≤ L) (hq : Q ≤ K)
    (T : Setoid (I × J)) :
    h T (L.prod K) + h T (P.prod Q) ≤ h T (P.prod K) + h T (L.prod Q) := by
  have h1 : P.prod K ≤ L.prod K := fun _ _ e => ⟨hp e.1,e.2⟩
  have h2 : L.prod Q ≤ L.prod K := fun _ _ e => ⟨e.1,hq e.2⟩
  have e : P.prod K ⊓ L.prod Q = P.prod Q := by
    rw [inf_prod,inf_eq_left.mpr hp,inf_eq_right.mpr hq]
  have ht := h_square h1 h2 (by rw [e,H_prod,H_prod,H_prod,H_prod]; ring) T
  rwa [e] at ht

theorem h_tensor (T : Setoid (I × J)) (L : Setoid I) (K : Setoid J) :
    h T (L.prod K) ≤ h T ((⊥ : Setoid I).prod K) + h T (L.prod (⊥ : Setoid J)) :=
  (le_add_of_nonneg_right (h_nonneg _ _)).trans (h_prod_square bot_le bot_le T)

theorem h_data {P Q : Setoid I} (he : P ≤ Q) (R L : Setoid I) :
    h Q L - h Q (R ⊓ L) ≤ h P L - h P (R ⊓ L) := by
  rw [h_compare Q R L,h_compare P R L]
  exact sub_le_sub_left (h_mono R (inf_le_inf_right _ he)) _

variable {E F : Type} [AddCommGroup E]

theorem h_fix_left (f : I → E) (g : J → E) (K : Setoid J) :
    h (Setoid.ker (fun w : I × J => f w.1 + g w.2)) ((⊥ : Setoid I).prod K) =
    h (Setoid.ker g) K := by
  rw [← h_snd g (⊥ : Setoid I) K]
  apply h_congr
  apply Setoid.ext
  intro w v
  change ((f w.1 + g w.2 = f v.1 + g v.2) ∧ w.1 = v.1 ∧ K w.2 v.2) ↔
    g w.2 = g v.2 ∧ w.1 = v.1 ∧ K w.2 v.2
  exact and_congr_left fun h => by rw [h.1,add_right_inj]

theorem h_fix_right (f : I → E) (g : J → E) (L : Setoid I) :
    h (Setoid.ker (fun w : I × J => f w.1 + g w.2)) (L.prod (⊥ : Setoid J)) =
    h (Setoid.ker f) L := by
  rw [← h_fst f L (⊥ : Setoid J)]
  apply h_congr
  apply Setoid.ext
  intro w v
  change ((f w.1 + g w.2 = f v.1 + g v.2) ∧ L w.1 v.1 ∧ w.2 = v.2) ↔
    f w.1 = f v.1 ∧ L w.1 v.1 ∧ w.2 = v.2
  exact and_congr_left fun h => by rw [h.2,add_left_inj]

namespace Draw
variable (X Y Z : Draw E)

theorem le_plus : X.ent ≤ (X.plus Y).ent := by
  unfold ent plus prod map
  dsimp only
  rw [← h_fix_right X.val Y.val X.lab]
  exact h_mono _ (fun _ _ e => ⟨e.1, (show (⊥ : Setoid Y.I) ≤ Y.lab from bot_le) e.2⟩)

theorem le_plus' : Y.ent ≤ (X.plus Y).ent :=
  (Y.le_plus X).trans_eq (Y.plus_comm X)

theorem diminish : ((X.plus Y).plus Z).ent + Y.ent ≤ (X.plus Y).ent + (Y.plus Z).ent := by
  let t := Setoid.ker (fun w : (X.I × Y.I) × Z.I => X.val w.1.1 + Y.val w.1.2 + Z.val w.2)
  have e : t = Setoid.comap (Equiv.prodAssoc X.I Y.I Z.I)
      (Setoid.ker (fun w : X.I × Y.I × Z.I => X.val w.1 + (Y.val w.2.1 + Z.val w.2.2))) := by
    apply Setoid.ext
    intro i j
    simp only [t,Setoid.ker_def,add_assoc]
    rfl
  have he (K : Setoid Z.I) :
      h t (((⊥ : Setoid X.I).prod Y.lab).prod K) =
      h (Setoid.ker (fun w : Y.I × Z.I => Y.val w.1 + Z.val w.2)) (Y.lab.prod K) := by
    rw [e,← h_fix_left X.val _ (Y.lab.prod K)]
    exact h_equiv (Equiv.prodAssoc X.I Y.I Z.I) (fun _ _ => Iff.rfl) (fun _ _ => and_assoc)
  have hx : (⊥ : Setoid X.I).prod Y.lab ≤ X.lab.prod Y.lab :=
    fun _ _ p => ⟨(show (⊥ : Setoid X.I) ≤ X.lab from bot_le) p.1,p.2⟩
  have ht := h_prod_square hx (show (⊥ : Setoid Z.I) ≤ Z.lab from bot_le) t
  rw [he,he,h_fix_right] at ht
  unfold t at ht
  rw [h_fix_right (fun w => X.val w.1 + Y.val w.2) Z.val (X.lab.prod Y.lab),add_comm (h _ (Y.lab.prod Z.lab))] at ht
  exact ht

theorem map_gain [AddCommGroup F] (f : E → F) (hf : ∀ x y, f (x+y) = f x + f y) :
    ((X.map f).plus (Y.map f)).ent - (Y.map f).ent ≤ (X.plus Y).ent - Y.ent := by
  let L := X.lab.prod Y.lab
  let R := (⊥ : Setoid X.I).prod Y.lab
  let P := Setoid.ker (fun w : X.I × Y.I => X.val w.1 + Y.val w.2)
  let Q := Setoid.ker (fun w : X.I × Y.I => f (X.val w.1) + f (Y.val w.2))
  have he : P ≤ Q := by
    intro i j h
    change f _ + f _ = f _ + f _
    rw [← hf,← hf]
    exact congrArg f h
  have hr : R ≤ L := fun _ _ p => ⟨(show (⊥ : Setoid X.I) ≤ X.lab from bot_le) p.1,p.2⟩
  have ht := h_data he R L
  rw [inf_eq_left.mpr hr] at ht
  unfold Q P R at ht
  rw [h_fix_left,h_fix_left (fun i => f (X.val i)) (fun j => f (Y.val j)) Y.lab] at ht
  exact ht

end Draw
end ThreeSensors.FD
