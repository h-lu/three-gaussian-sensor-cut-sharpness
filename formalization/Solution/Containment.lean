module

public import Solution.SeriesGain

/-! Containment of a labeled uncertainty means zero gain when a fresh
copy is added to the containing one. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Asymp.Series
variable {s : World} {E F : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

def Below (X Y : Series s E) : Prop := (X.plus Y).ent = Y.ent
def Stable (X : Series s E) : Prop := X.Below X
def Same (X Y : Series s E) : Prop := X.Below Y ∧ Y.Below X

variable {X Y Z T : Series s E}

theorem below_of_le (h : (X.plus Y).ent ≤ Y.ent) : X.Below Y :=
  le_antisymm h (X.le_plus' Y)

theorem Below.eq (h : X.Below Y) : (X.plus Y).ent = Y.ent := h
theorem Below.eq' (h : X.Below Y) : (Y.plus X).ent = Y.ent := (Y.plus_comm X).trans h
theorem Below.mono (h : X.Below Y) : X.ent ≤ Y.ent := (X.le_plus Y).trans_eq h.eq

theorem Below.map (h : X.Below Y) (f : E →ₗ[ℝ] F) : (X.map f).Below (Y.map f) :=
  below_of_le (sub_nonpos.mp ((X.map_gain Y f).trans (sub_nonpos.mpr h.eq.le)))

theorem Below.more (h : X.Below Y) (Z : Series s E) : X.Below (Y.plus Z) := by
  apply below_of_le
  rw [← plus_assoc]
  linarith [X.diminish Y Z,h.eq]

theorem Below.more' (h : X.Below Y) (Z : Series s E) : X.Below (Z.plus Y) := by
  apply below_of_le
  rw [← plus_assoc,plus_swap,plus_comm Z Y,plus_assoc,(h.more _).eq]

theorem Below.replace (h : X.Below Y) (Z : Series s E) :
    (X.plus Z).ent ≤ (Y.plus Z).ent := by
  have hs := le_plus (X.plus Z) Y
  rwa [plus_swap,plus_assoc,(h.more _).eq] at hs

theorem Below.trans (h : X.Below Y) (h' : Y.Below Z) : X.Below Z :=
  below_of_le ((h.replace Z).trans_eq h'.eq)

theorem Below.plus (h : X.Below Z) (h' : Y.Below Z) : (X.plus Y).Below Z := by
  unfold Below
  rw [plus_assoc,(h.more' Y).eq,h'.eq]

theorem Below.diminish (h : X.Below Y) (Z : Series s E) :
    (Y.plus Z).ent - Y.ent ≤ (X.plus Z).ent - X.ent := by
  have he := Y.diminish X Z
  rw [plus_assoc,plus_comm Y (X.plus Z),plus_assoc,(h.more' Z).eq,plus_comm Z Y,h.eq'] at he
  linarith

theorem Below.pair (h : X.Below Y) (k : Z.Below T) :
    (X.plus Z).Below (Y.plus T) := (h.more T).plus (k.more' Y)

theorem Below.same (h : X.Below Y) (he : Y.ent ≤ X.ent) : X.Same Y :=
  ⟨h,below_of_le (h.eq'.le.trans he)⟩

theorem Same.symm (h : X.Same Y) : Y.Same X := ⟨h.2,h.1⟩
theorem Same.ent_eq (h : X.Same Y) : X.ent = Y.ent := le_antisymm h.1.mono h.2.mono

theorem Same.trans (h : X.Same Y) (k : Y.Same Z) : X.Same Z :=
  ⟨h.1.trans k.1,k.2.trans h.2⟩

theorem Same.map (h : X.Same Y) (f : E →ₗ[ℝ] F) : (X.map f).Same (Y.map f) :=
  ⟨h.1.map f,h.2.map f⟩

theorem Same.plus (h : X.Same Y) (k : Z.Same T) : (X.plus Z).Same (Y.plus T) :=
  ⟨h.1.pair k.1,h.2.pair k.2⟩

theorem Stable.below (h : X.Stable) : X.Below X := h
theorem Stable.same (h : X.Stable) : X.Same X := ⟨h,h⟩
theorem Stable.eq (h : X.Stable) : (X.plus X).ent = X.ent := h

theorem Stable.map (h : X.Stable) (f : E →ₗ[ℝ] F) : (X.map f).Stable := h.below.map f

theorem Stable.plus (h : X.Stable) (h' : Y.Stable) : (X.plus Y).Stable :=
  h.below.pair h'.below

theorem Stable.left (h : X.Stable) (Y : Series s E) : X.Below (X.plus Y) := h.below.more _
theorem Stable.right (h : X.Stable) (Y : Series s E) : X.Below (Y.plus X) := h.below.more' _

theorem Stable.neg (h : X.Stable) : X.neg.Same X := by
  have he := triangle X X X
  rw [h.eq,plus_comm X X.neg] at he
  exact (below_of_le (show (X.neg.plus X).ent ≤ X.ent by linarith)).same X.ent_neg.ge

theorem Stable.rational (h : X.Stable) (r : ℚ) (hr : r ≠ 0) : (X.scale r).Same X := by
  have he := X.rational_change X r
  rw [h.eq,plus_comm X (X.scale _),show 2*X.ent-X.ent-X.ent = 0 by ring,mul_zero,add_zero] at he
  exact (below_of_le he).same (X.scale_eq (by exact_mod_cast hr : (r:ℝ) ≠ 0)).ge

theorem below_of_zero (h : X.ent = 0) (Y : Series s E) : X.Below Y := by
  apply below_of_le
  simpa [h] using X.plus_le Y

theorem Same.stable (h : X.Same Y) : X.Stable := h.1.trans h.2

theorem Stable.tagged (h : X.Stable) {L : Label X.sample} (hl : L ≤ X.lab) :
    (X.tagged L).Below X := below_of_le ((X.plus_tagged X L hl).trans_eq h.eq)

end ThreeSensors.Asymp.Series
