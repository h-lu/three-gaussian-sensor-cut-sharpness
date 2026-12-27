module

public import Solution.SeriesProduct

/-! Appending a linear observation and taking the meet of two labeled
uncertainties. In the meet, both projections agree up to the given label. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Asymp.Series

variable {s : World} {E F : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] {X Y Z : Series s E}

theorem Stable.given (h : X.Stable) (f : E →ₗ[ℝ] F) : (X.given f).Stable := by
  apply below_of_le
  have hl : ((X.given f).plus (X.given f)).lab ≤ ((X.plus X).given f).lab := by
    intro i ω a b e
    refine ⟨?_,e.1.2,e.2.2⟩
    change f (X.X i a.1 + X.X i a.2) = f (X.X i b.1 + X.X i b.2)
    rw [map_add,map_add]
    exact congrArg₂ (· + ·) e.1.1 e.2.1
  have he : ((X.given f).plus (X.given f)).ent ≤ ((X.plus X).given f).ent :=
    Label.h_mono ((X.plus X).value) hl
  rw [ent_given]
  rwa [ent_given,map_plus,h.eq,(h.map f).eq] at he

theorem Stable.given_below (h : X.Stable) (f : E →ₗ[ℝ] F) :
    (X.given f).Below X := h.tagged inf_le_right

theorem given_vanish (X : Series s E) (f : E →ₗ[ℝ] F) :
    ((X.given f).map f).ent = 0 :=
  Label.h_zero (P := (X.map f).value) (L := (X.given f).lab) inf_le_left

def diff (E : Type) [AddCommGroup E] [Module ℝ E] :=
  LinearMap.fst ℝ E E - LinearMap.snd ℝ E E

def meet (X Y : Series s E) :=
  ((X.prod Y).given (diff E)).map (LinearMap.fst ℝ E E)

theorem Stable.meet (hx : X.Stable) (hy : Y.Stable) : (X.meet Y).Stable :=
  ((hx.prod hy).given _).map _

theorem meet_left (hx : X.Stable) (hy : Y.Stable) : (X.meet Y).Below X :=
  (((hx.prod hy).given_below (diff E)).map (LinearMap.fst ℝ E E)).trans (fst_below hx.below Y)

theorem meet_right (hx : X.Stable) (hy : Y.Stable) : (X.meet Y).Below Y := by
  have hh := (((hx.prod hy).given_below (diff E)).map
    (LinearMap.snd ℝ E E)).trans (snd_below hy.below X)
  exact hh.residual ((X.prod Y).given_vanish (diff E))

theorem ent_diff (X Y : Series s E) : ((X.prod Y).map (diff E)).ent = (X.plus Y.neg).ent := by
  apply World.Val.eq ((X.prod Y).map (diff E)).val (X.plus Y.neg).val
  intro i ω
  refine FD.Draw.ent_congr (Equiv.refl (X.sample.I i × Y.sample.I i)) ?_ (fun _ _ => Iff.rfl)
  exact fun _ => sub_eq_add_neg _ _

theorem ent_meet_sub (X Y : Series s E) :
    (X.meet Y).ent = X.ent + Y.ent - (X.plus Y.neg).ent := by
  rw [meet,ent_given_map,← ent_prod]
  have hj : Function.Injective ((diff E).prod (LinearMap.fst ℝ E E)) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have h₁ : a = c := congrArg Prod.snd h
    have h₂ : a-b = c-d := congrArg Prod.fst h
    rw [h₁] at h₂
    exact Prod.ext h₁ (sub_right_inj.mp h₂)
  rw [ent_inj _ hj]
  rw [ent_diff]

theorem meet_law (X : Series s E) (hy : Y.Stable) :
    (X.plus Y).ent + (X.meet Y).ent = X.ent + Y.ent := by
  have he : (X.plus Y.neg).ent = (X.plus Y).ent := by
    rw [plus_comm,plus_comm X Y]
    exact le_antisymm (hy.neg.1.replace X) (hy.neg.2.replace X)
  rw [ent_meet_sub,he]
  ring

theorem meet_plus (X Y Z : Series s E) :
    ((X.meet Y).plus Z).ent + (X.plus Y.neg).ent ≤
      (X.plus Z).ent + (Y.plus Z).ent := by
  let A := LinearMap.fst ℝ E E
  let B := LinearMap.snd ℝ E E
  let P := LinearMap.fst ℝ (E × E) E
  let Q := LinearMap.snd ℝ (E × E) E
  let f := A.comp P + Q
  let g := B.comp P + Q
  let d := (diff E).comp P
  let T := (X.prod Y).prod Z
  have hc : ((X.meet Y).plus Z).ent = ((T.given d).map f).ent := by
    have he : ((X.meet Y).plus Z).lab = (T.given d).lab := by
      apply Label.ext
      intro i ω a b
      exact and_assoc
    exact congrArg (Label.h (T.map f).value) he
  have hu : (T.map (d.prod f)).ent ≤ (T.map f).ent + (T.map g).ent := by
    apply observe_pair
    rintro ⟨⟨a,b⟩,z⟩ h₁ h₂
    change a+z = 0 at h₁
    change b+z = 0 at h₂
    change (a-b,a+z) = (0,0)
    rw [h₁,sub_eq_zero.mpr (add_right_cancel (h₁.trans h₂.symm))]
  have h₁ : (T.map f).ent = (X.plus Z).ent := fst_plus_ent X Y Z
  have h₂ : (T.map g).ent = (Y.plus Z).ent := snd_plus_ent X Y Z
  have h₃ : (T.map d).ent = (X.plus Y.neg).ent := by
    exact (prod_fst_ent ((X.prod Y).map (diff E)) Z).trans (ent_diff X Y)
  rw [hc,ent_given_map,h₃,sub_add_cancel,← h₁,← h₂]
  exact hu

theorem Below.meet (hx : Z.Below X) (hy : Z.Below Y) : Z.Below (X.meet Y) := by
  apply below_of_le
  rw [plus_comm,ent_meet_sub]
  linarith [meet_plus X Y Z,hx.eq',hy.eq']

end ThreeSensors.Asymp.Series
