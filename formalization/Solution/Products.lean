module

public import Solution.Slice

/-! Product label identities, including the entropy tensor inequality
in a form convenient for testing two independent shifts. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Asymp.Label
variable {s : World} {U V : Sample s} (P Q : Label (U.prod V)) (L : Label U) (K : Label V)

theorem prod_mono {L A : Label U} {K B : Label V} (hl : L ≤ A) (hk : K ≤ B) :
    L.prod K ≤ A.prod B := fun i ω _ _ h => ⟨hl i ω h.1,hk i ω h.2⟩

theorem left_le_prod {L A : Label U} (h : L ≤ A) (V : Sample s) :
    L.left V ≤ A.left V := prod_mono h le_rfl

def swap : Label (V.prod U) := P.pull (fun _ => Prod.swap)

theorem swap_h : P.swap.h Q.swap = P.h Q :=
  (P.swap.val Q.swap).eq (P.val Q) (fun i _ => FD.h_equiv
    (Equiv.prodComm (V.I i) (U.I i)) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl))

theorem swap_prod : (L.prod K).swap = K.prod L :=
  ext fun _ _ _ _ => and_comm

theorem slice_left (j : ∀ i, V.I i) : (L.left V).slice j = L :=
  ext fun _ _ _ _ => ⟨And.left,fun h => ⟨h,trivial⟩⟩

theorem fix_right {r : ℝ} (h : ∀ j : ∀ i, V.I i, (P.slice j).h L = r) :
    P.h (L.prod (⊥ : Label V)) = r := by
  rw [← left_right]
  apply h_slice
  intro j
  rw [slice_left]
  exact h _

theorem fix_right_zero (h : ∀ j : ∀ i, V.I i, (P.slice j).h L = 0) :
    P.h (L.prod (⊥ : Label V)) = 0 := P.fix_right L h

theorem tensor_zero (h : ∀ j : ∀ i, V.I i, (P.slice j).h L = 0)
    (h' : ∀ j : ∀ i, U.I i, (P.swap.slice j).h K = 0) :
    P.h (L.prod K) = 0 := by
  have he := P.swap_h ((⊥ : Label U).prod K)
  rw [swap_prod,P.swap.fix_right_zero K h'] at he
  refine le_antisymm ((P.h_tensor L K).trans ?_) (nonneg _ _)
  rw [← he,P.fix_right_zero L h,add_zero]

theorem h_left : (L.left V).h (L.prod K) = 0 :=
  h_zero (prod_mono le_rfl le_top)

theorem left_h (A : Label U) : (L.left V).h (A.prod K) = L.h A := by
  rw [left,h_prod,top_h,add_zero]

theorem right_h (A : Label V) : (right U K).h (L.prod A) = K.h A := by
  rw [right,h_prod,top_h,zero_add]

theorem prod_top (U V : Sample s) : (⊤ : Label U).prod (⊤ : Label V) = ⊤ :=
  top_unique fun _ _ _ _ _ => ⟨trivial,trivial⟩

theorem prod_bot (U V : Sample s) : (⊥ : Label U).prod (⊥ : Label V) = ⊥ :=
  bot_unique fun _ _ _ _ h => Prod.ext h.1 h.2

end ThreeSensors.Asymp.Label
