module

public import Solution.ProductEntropy

/-! Finite draws carry a label. Sums of draws use fresh product samples,
whereas a projection of one draw retains its original sample and label. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FD

structure Draw (E : Type) where
  I : Type
  [finite : Fintype I]
  [inhabited : Nonempty I]
  val : I → E
  lab : Setoid I

attribute [instance] Draw.finite Draw.inhabited

namespace Draw
variable {E F G : Type}

def ent (X : Draw E) := h (Setoid.ker X.val) X.lab

def map (X : Draw E) (f : E → F) : Draw F where
  I := X.I
  val i := f (X.val i)
  lab := X.lab

def prod (X : Draw E) (Y : Draw F) : Draw (E × F) where
  I := X.I × Y.I
  val w := (X.val w.1,Y.val w.2)
  lab := X.lab.prod Y.lab

def given (X : Draw E) (f : E → F) : Draw E where
  I := X.I
  val := X.val
  lab := Setoid.ker (fun i => f (X.val i)) ⊓ X.lab

theorem ent_prod (X : Draw E) (Y : Draw F) : (X.prod Y).ent = X.ent + Y.ent := by
  unfold ent prod
  dsimp only
  rw [ker_prod,h_prod]

theorem ent_given (X : Draw E) (f : E → F) :
    (X.given f).ent = X.ent - (X.map f).ent := by
  have he : Setoid.ker X.val ⊓ X.lab ≤ Setoid.ker (fun i => f (X.val i)) :=
    fun _ _ e => congrArg f e.1
  exact eq_sub_of_add_eq' (h_add_eq he)

theorem ent_map_le (X : Draw E) (f : E → F) : (X.map f).ent ≤ X.ent :=
  h_anti X.lab (show Setoid.ker X.val ≤ Setoid.ker (fun i => f (X.val i)) from
    fun _ _ e => congrArg f e)

theorem ent_map_of_injective (X : Draw E) {f : E → F} (hf : Function.Injective f) :
    (X.map f).ent = X.ent :=
  congrArg (fun P => h P X.lab) (show Setoid.ker (fun i => f (X.val i)) =
    Setoid.ker X.val from Setoid.ext fun _ _ => hf.eq_iff)

theorem ent_equiv {X : Draw E} {Y : Draw F} (e : X.I ≃ Y.I)
    (he : ∀ i j, X.val i = X.val j ↔ Y.val (e i) = Y.val (e j))
    (hl : ∀ i j, X.lab i j ↔ Y.lab (e i) (e j)) :
    X.ent = Y.ent := h_equiv e he hl

theorem ent_congr {X Y : Draw E} (e : X.I ≃ Y.I)
    (he : ∀ i, X.val i = Y.val (e i)) (hl : ∀ i j, X.lab i j ↔ Y.lab (e i) (e j)) :
    X.ent = Y.ent := ent_equiv e (fun _ _ => by rw [he,he]) hl

theorem ent_pair_le (X : Draw E) (f : E → F) (g : E → G) :
    (X.map (fun x => (f x,g x))).ent ≤ (X.map f).ent + (X.map g).ent := by
  unfold ent map
  dsimp only
  rw [ker_pair]
  apply h_subadd

theorem ent_le_of_fn {X : Draw E} {f : E → F} {g : E → G}
    (he : ∀ x y, f x = f y → g x = g y) :
    (X.map g).ent ≤ (X.map f).ent :=
  h_anti X.lab (show Setoid.ker (fun i => f (X.val i)) ≤
    Setoid.ker (fun i => g (X.val i)) from fun _ _ e => he _ _ e)

variable [AddCommGroup E]

def plus (X Y : Draw E) := (X.prod Y).map (fun w => w.1 + w.2)

def neg (X : Draw E) := X.map (fun x => -x)

theorem plus_comm (X Y : Draw E) : (X.plus Y).ent = (Y.plus X).ent :=
  ent_congr (Equiv.prodComm X.I Y.I) (fun _ => add_comm _ _) (fun _ _ => and_comm)

theorem plus_assoc (X Y Z : Draw E) :
    ((X.plus Y).plus Z).ent = (X.plus (Y.plus Z)).ent :=
  ent_congr (Equiv.prodAssoc X.I Y.I Z.I) (fun _ => add_assoc _ _ _) (fun _ _ => and_assoc)

theorem plus_swap (X Y Z : Draw E) :
    ((X.plus Y).plus Z).ent = ((X.plus Z).plus Y).ent :=
  ent_congr ((Equiv.prodAssoc X.I Y.I Z.I).trans
    ((Equiv.prodCongr (Equiv.refl X.I) (Equiv.prodComm Y.I Z.I)).trans
      (Equiv.prodAssoc X.I Z.I Y.I).symm)) (fun _ => add_right_comm _ _ _)
    (fun _ _ => ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩)

theorem ent_neg (X : Draw E) : X.neg.ent = X.ent :=
  ent_map_of_injective X neg_injective

theorem neg_both (X Y : Draw E) : (X.neg.plus Y.neg).ent = (X.plus Y).ent := by
  rw [← ent_neg (X.plus Y)]
  exact ent_congr (Equiv.refl (X.I × Y.I))
    (fun _ => (neg_add _ _).symm) (fun _ _ => Iff.rfl)

theorem sub_swap (X Y : Draw E) : (X.plus Y.neg).ent = (Y.plus X.neg).ent := by
  rw [← ent_neg (Y.plus X.neg)]
  apply ent_congr (Equiv.prodComm X.I Y.I) _ (fun _ _ => and_comm)
  intro i
  change X.val i.1 + -Y.val i.2 = -(Y.val i.2 + -X.val i.1)
  abel

theorem plus_le (X Y : Draw E) : (X.plus Y).ent ≤ X.ent + Y.ent :=
  ((X.prod Y).ent_map_le _).trans_eq (ent_prod X Y)

end Draw
end ThreeSensors.FD
