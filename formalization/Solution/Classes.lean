module

public import Solution.EntropyFiber
public import Solution.Weights

/-! The partially ordered set of stable uncertainties, identified by their
lower sets. The sum and constrained intersection give its lattice operations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp

structure Uncertainty (s : World) (E : Type) [AddCommGroup E] [Module ℝ E] where
  lower : Set (Series s E)
  principal : ∃ X : Series s E, X.Stable ∧ lower = {Y | Y.Below X}

namespace Uncertainty
open Series
variable {s : World} {E : Type} [AddCommGroup E] [Module ℝ E] {X Y : Series s E}

def of (X : Series s E) (h : X.Stable) : Uncertainty s E :=
  ⟨{Y | Y.Below X},X,h,rfl⟩

theorem lower_injective : Function.Injective (lower (s := s) (E := E)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases h
  rfl

instance : PartialOrder (Uncertainty s E) := PartialOrder.lift lower lower_injective

theorem of_le {hx : X.Stable} {hy : Y.Stable} :
    of X hx ≤ of Y hy ↔ X.Below Y :=
  ⟨fun h => h (show X ∈ (of X hx).lower from hx),
    fun h _ ht => Below.trans ht h⟩

theorem of_eq {hx : X.Stable} {hy : Y.Stable} :
    of X hx = of Y hy ↔ X.Same Y := by rw [le_antisymm_iff,of_le,of_le]; rfl

variable (A B : Uncertainty s E)

def rep : Series s E := A.principal.choose

theorem stable : A.rep.Stable := A.principal.choose_spec.1

@[simp] theorem of_rep : of A.rep A.stable = A :=
  lower_injective A.principal.choose_spec.2.symm

@[elab_as_elim] theorem induction {motive : Uncertainty s E → Prop}
    (a : Uncertainty s E) (h : ∀ X : Series s E, ∀ hx, motive (of X hx)) : motive a :=
  a.of_rep ▸ h a.rep a.stable

theorem le_iff {A B : Uncertainty s E} : A ≤ B ↔ A.rep.Below B.rep := by
  rw [← of_le (hx := A.stable) (hy := B.stable),of_rep,of_rep]

def dim := A.rep.ent

theorem dim_of (hx : X.Stable) : (of X hx).dim = X.ent :=
  (of_eq.mp (of_rep (of X hx))).ent_eq

instance : Lattice (Uncertainty s E) where
  sup A B := of (A.rep.plus B.rep) (A.stable.plus B.stable)
  le_sup_left A B := by
    nth_rw 1 [← A.of_rep]
    exact of_le.mpr (A.stable.left _)
  le_sup_right A B := by
    nth_rw 1 [← B.of_rep]
    exact of_le.mpr (B.stable.right _)
  sup_le A B C ha hb := by
    rw [← C.of_rep]
    exact of_le.mpr ((le_iff.mp ha).plus (le_iff.mp hb))
  inf A B := of (A.rep.meet B.rep) (A.stable.meet B.stable)
  inf_le_left A B := by
    exact (of_le.mpr (meet_left A.stable B.stable)).trans_eq A.of_rep
  inf_le_right A B := by
    exact (of_le.mpr (meet_right A.stable B.stable)).trans_eq B.of_rep
  le_inf A B C hb hc := by
    rw [← A.of_rep]
    exact of_le.mpr ((le_iff.mp hb).meet (le_iff.mp hc))

instance : OrderBot (Uncertainty s E) where
  bot := of (empty s E) (below_of_zero (ent_empty _ _) _)
  bot_le A := (of_le.mpr (below_of_zero (ent_empty _ _) A.rep)).trans_eq A.of_rep

theorem sup_of (hx : X.Stable) (hy : Y.Stable) :
    of X hx ⊔ of Y hy = of (X.plus Y) (hx.plus hy) :=
  le_antisymm (sup_le (of_le.mpr (hx.left _)) (of_le.mpr (hy.right _)))
    (by
      have he (T : Uncertainty s E) (h₁ : of X hx ≤ T) (h₂ : of Y hy ≤ T) :
          of (X.plus Y) (hx.plus hy) ≤ T := by
        induction T using induction with
        | h Z hz => exact of_le.mpr ((of_le.mp h₁).plus (of_le.mp h₂))
      exact he _ le_sup_left le_sup_right)

theorem inf_of (hx : X.Stable) (hy : Y.Stable) :
    of X hx ⊓ of Y hy = of (X.meet Y) (hx.meet hy) := by
  apply le_antisymm _ (le_inf (of_le.mpr (meet_left hx hy)) (of_le.mpr (meet_right hx hy)))
  have he (T : Uncertainty s E) (h₁ : T ≤ of X hx) (h₂ : T ≤ of Y hy) :
      T ≤ of (X.meet Y) (hx.meet hy) := by
    induction T using induction with
    | h Z hz => exact of_le.mpr ((of_le.mp h₁).meet (of_le.mp h₂))
  exact he _ inf_le_left inf_le_right

def dimension (s : World) (E : Type) [AddCommGroup E] [Module ℝ E] :
    Dimension (Uncertainty s E) where
  h := dim
  zero := (dim_of (X := empty s E) (below_of_zero (ent_empty _ _) _)).trans (ent_empty s E)
  mono _ _ h := (le_iff.mp h).mono
  law A B := by
    change (of _ _).dim + (of _ _).dim = A.rep.ent + B.rep.ent
    rw [dim_of,dim_of]
    exact meet_law _ B.stable

theorem eq_of_le {A B : Uncertainty s E} (h : A ≤ B) (he : B.dim ≤ A.dim) : A = B :=
  le_antisymm h (le_iff.mpr ((le_iff.mp h).same he).2)

end Uncertainty
end ThreeSensors.Asymp
