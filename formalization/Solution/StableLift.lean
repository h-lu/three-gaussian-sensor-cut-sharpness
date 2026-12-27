module

public import Solution.Thin
public import Solution.EntropyFiber

/-! A common lift through any linear map. We take the product of a full
sample and the prescribed stable uncertainty and append the discrepancy
of the two observations. A stable refinement retains the quotient rank. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp.Series
variable {s : World} {E F G : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
  {X Y : Series s E}

theorem Below.given_of_zero (h : X.Below Y) {f : E →ₗ[ℝ] F}
    (hz : ∀ i t, f (X.X i t) = 0) : X.Below (Y.given f) := by
  have he : (X.plus (Y.given f)).lab ≤ ((X.plus Y).given f).lab := by
    intro i ω a b e
    refine ⟨?_,e.1,e.2.2⟩
    change f (X.X i a.1 + Y.X i a.2) = f (X.X i b.1 + Y.X i b.2)
    rw [map_add,map_add,hz,hz,zero_add,zero_add]
    exact e.2.1
  apply below_of_le
  have hl : (X.plus (Y.given f)).ent ≤ ((X.plus Y).given f).ent :=
    Label.h_mono (X.plus Y).value he
  rw [ent_given,map_plus,h.eq,(h.map f).eq] at hl
  rwa [ent_given]

theorem stable_pullback [FiniteDimensional ℝ E] {Z : Series s G} (hs : Z.Stable)
    (g : E →ₗ[ℝ] G) (hg : (X.map g).Below Z) :
    ∃ U : Series s E, U.Stable ∧ X.Below U ∧ (U.map g).Below Z := by
  let A := full s E
  let fst := LinearMap.fst ℝ E G
  let snd := LinearMap.snd ℝ E G
  let d := g.comp fst - snd
  let B := A.prod Z
  have ha : A.Stable := A.full_below (ent_full _ _)
  have hb : B.Stable := ha.prod hs
  let V := B.given d
  have h : (X.map (LinearMap.id.prod g)).Below B :=
    joint_below (T := X.map (LinearMap.id.prod g)) (X := A) (Y := Z)
      (X.full_below (ent_full s E)) hg
  have hv : (X.map (LinearMap.id.prod g)).Below V := h.given_of_zero (by
    intro i t
    change g (X.X i t) - g (X.X i t) = 0
    exact sub_self _)
  have hz : (V.map snd).Below Z :=
    ((hb.given_below d).map snd).trans (snd_below hs.below A)
  refine ⟨V.map fst,(hb.given d).map _,hv.map fst,?_⟩
  exact hz.residual (g := g.comp fst) (B.given_vanish d)

theorem stable_lift [FiniteDimensional ℝ E] {Z : Series s G} (hs : Z.Stable)
    (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G) (hg : (X.map g).Below Z)
    (hf : (X.map f).ent = finrank ℝ f.range) :
    ∃ T : Series s E, T.Stable ∧ (T.map g).Below Z ∧
      T.ent = finrank ℝ f.range ∧ (T.map f).ent = finrank ℝ f.range := by
  obtain ⟨U,hu,hx,hg'⟩ := stable_pullback hs g hg
  have hr := le_antisymm (U.rank_le f) (hf.ge.trans (hx.map f).mono)
  obtain ⟨T,ht,ht',he,he'⟩ := hu.thin f
  exact ⟨T,ht,(ht'.map _).trans hg',he.trans hr,he'.trans hr⟩

end ThreeSensors.Asymp.Series
