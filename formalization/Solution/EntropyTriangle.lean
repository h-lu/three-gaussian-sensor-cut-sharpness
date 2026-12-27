module

public import Solution.EntropyGain

/-! A joint observation which retains an independent summand. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FD.Draw
variable {E F G : Type} [AddCommGroup E]

theorem retain (X : Draw F) (Z : Draw E) (f g : F → E) :
    (X.map (fun x => f x + g x)).ent + Z.ent ≤
    ((X.map f).plus Z).ent + ((X.map g).plus Z.neg).ent := by
  let L := X.lab.prod Z.lab
  let S := (⊥ : Setoid X.I).prod Z.lab
  let P := Setoid.ker (fun w : X.I × Z.I => f (X.val w.1) + Z.val w.2)
  let Q := Setoid.ker (fun w : X.I × Z.I => g (X.val w.1) + -Z.val w.2)
  let R := Setoid.ker (fun w : X.I × Z.I => f (X.val w.1) + g (X.val w.1))
  have hr : P ⊓ Q ⊓ L ≤ R := by
    intro i j e
    have h1 : f (X.val i.1) + Z.val i.2 = f (X.val j.1) + Z.val j.2 := e.1.1
    have h2 : g (X.val i.1) + -Z.val i.2 = g (X.val j.1) + -Z.val j.2 := e.1.2
    change f (X.val i.1) + g (X.val i.1) = f (X.val j.1) + g (X.val j.1)
    simpa only [add_add_add_comm (f _) (Z.val _) (g _),add_neg_cancel,add_zero]
      using congrArg₂ (· + ·) h1 h2
  have hs : S ≤ R ⊓ L := by
    intro i j e
    have h : i.1 = j.1 := e.1
    exact ⟨by change f _ + g _ = f _ + g _; rw [h],
      (show (⊥ : Setoid X.I) ≤ X.lab from bot_le) e.1,e.2⟩
  have ht := h_subadd P Q L
  rw [← h_add_eq hr] at ht
  have hu := (h_mono (P ⊓ Q) hs).trans' (h_anti S (show P ⊓ Q ≤ P from inf_le_left))
  have hv := (add_le_add le_rfl hu).trans ht
  unfold R P S L at hv
  rw [h_fst (fun i => f (X.val i) + g (X.val i)),
    h_fix_left (fun i => f (X.val i)) Z.val] at hv
  exact hv

theorem plus_prod_fst (X : Draw F) (Y : Draw G) (Z : Draw E) (f : F → E) :
    (((X.prod Y).map (fun x => f x.1)).plus Z).ent = ((X.map f).plus Z).ent := by
  have e := h_fst (fun w : X.I × Z.I => f (X.val w.1) + Z.val w.2)
    (X.lab.prod Z.lab) Y.lab
  refine Eq.trans ?_ e
  exact h_equiv ((Equiv.prodAssoc X.I Y.I Z.I).trans
    ((Equiv.prodCongr (Equiv.refl X.I) (Equiv.prodComm Y.I Z.I)).trans
      (Equiv.prodAssoc X.I Z.I Y.I).symm)) (fun _ _ => Iff.rfl)
    (fun _ _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩)

theorem plus_prod_snd (X : Draw F) (Y : Draw G) (Z : Draw E) (f : G → E) :
    (((X.prod Y).map (fun x => f x.2)).plus Z).ent = ((Y.map f).plus Z).ent := by
  have e := h_snd (fun w : Y.I × Z.I => f (Y.val w.1) + Z.val w.2)
    X.lab (Y.lab.prod Z.lab)
  refine Eq.trans ?_ e
  exact h_equiv (Equiv.prodAssoc X.I Y.I Z.I) (fun _ _ => Iff.rfl) (fun _ _ => and_assoc)

theorem triangle (X Y Z : Draw E) :
    (X.plus Y.neg).ent + Z.ent ≤ (X.plus Z).ent + (Y.plus Z).ent := by
  have ht := retain (X.prod Y) Z (fun x => x.1) (fun x => -x.2)
  rw [plus_prod_fst X Y Z (fun x => x),plus_prod_snd X Y Z.neg (fun x => -x)] at ht
  exact ht.trans_eq (congrArg (_ + ·) (neg_both Y Z))

theorem reflect (X Y : Draw E) :
    (X.plus Y.neg).ent + Y.ent ≤ (X.plus Y).ent + (Y.plus Y.neg).ent := by
  have ht := diminish X Y Y.neg
  rw [plus_swap] at ht
  exact (add_le_add (le_plus (X.plus Y.neg) Y) le_rfl).trans ht

theorem diff_triangle (X Y Z : Draw E) :
    (X.plus Y.neg).ent + Z.ent ≤ (X.plus Z.neg).ent + (Z.plus Y.neg).ent := by
  have ht := triangle X Y Z.neg
  rwa [ent_neg,sub_swap Y Z] at ht

end ThreeSensors.FD.Draw
