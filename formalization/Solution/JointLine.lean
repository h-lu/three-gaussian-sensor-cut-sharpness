module

public import Solution.GridGeometry
import Mathlib.Tactic.Module

/-! A single conditioned triple realizes the intersection with a sum.
Its first and second coordinates and their sum lie below the three input
uncertainties, respectively. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Asymp.Series
open Uncertainty
variable {s : World} {E F : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] {X Y Z : Series s E}

theorem Below.rational {T : Series s F} {f : F →ₗ[ℝ] E}
    (h : (T.map f).Below X) (hx : X.Stable) (t : ℚ) :
    (T.map ((t:ℝ) • f)).Below X := by
  by_cases ht : t = 0
  · rw [ht,Rat.cast_zero,zero_smul]
    exact below_of_zero (T.map_zero E) _
  let u : E →ₗ[ℝ] E := (t:ℝ) • LinearMap.id
  have he := (h.map u).trans (hx.rational t ht).1
  rw [map_map,show u.comp f = (t:ℝ) • f from rfl] at he
  exact he

theorem joint_line (hx : X.Stable) (hy : Y.Stable) (hz : Z.Stable) :
    ∃ (T : Series s (E × E × E)) (A B : (E × E × E) →ₗ[ℝ] E),
      T.Stable ∧ (T.map A).Below X ∧ (T.map B).Below Y ∧ (T.map (A+B)).Below Z ∧
      (X.meet (Y.plus Z)).Below (T.map A) := by
  let A := LinearMap.fst ℝ E (E × E)
  let P := LinearMap.snd ℝ E (E × E)
  let C := (LinearMap.fst ℝ E E).comp P
  let B := (LinearMap.snd ℝ E E).comp P
  let D := A - (C + -B)
  let R := X.prod (Z.prod Y)
  let T := R.given D
  have hR : R.Stable := hx.prod (hz.prod hy)
  have hT : T.Below R := hR.given_below D
  have hB : (T.map B).Below Y :=
    ((hT.map P).trans (snd_below (hz.prod hy).below X) |>.map
      (LinearMap.snd ℝ E E)).trans (snd_below hy.below Z)
  have hC : (T.map C).Below Z :=
    ((hT.map P).trans (snd_below (hz.prod hy).below X) |>.map
      (LinearMap.fst ℝ E E)).trans (fst_below hz.below Y)
  refine ⟨T,A,B,hR.given D,(hT.map A).trans (fst_below hx.below _),hB,
    hC.residual ?_,?_⟩
  · rw [show A+B-C = D by unfold D; abel]
    exact R.given_vanish _
  · have hs : (Y.plus Z).Below (Z.plus Y.neg) :=
      (hy.below.trans hy.neg.2 |>.more' Z).plus (hz.left _)
    have hu := (meet_left hx (hy.plus hz)).meet ((meet_right hx (hy.plus hz)).trans hs)
    exact hu

theorem core_line {T : Series s F} {A B : F →ₗ[ℝ] E} (ht : T.Stable) (t : ℚ)
    (hx : X.Stable) (hy : Y.Stable) (hz : Z.Stable)
    (hA : (T.map A).Below X) (hB : (T.map B).Below Y) (hC : (T.map (A+B)).Below Z) :
    let W := T.map (A + (t:ℝ) • B)
    W.Below (X.plus Y) ∧ W.Below (X.plus Z) ∧ W.Below (Y.plus Z) ∧
      (T.map A).Below (W.plus Y) := by
  intro W
  refine ⟨hA.dependent (hB.rational hy t),?_,?_,?_⟩
  · have he := (hA.rational hx (1-t)).dependent (hC.rational hz t)
    rw [show (((1-t : ℚ) : ℝ) • A + (t:ℝ) • (A+B)) = A + (t:ℝ) • B by push_cast; module] at he
    exact he
  · have he := (hB.rational hy (t-1)).dependent hC
    rw [show (((t-1 : ℚ) : ℝ) • B + (A+B)) = A + (t:ℝ) • B by push_cast; module] at he
    exact he
  · have hw : (T.map (A + (t:ℝ) • B)).Below W := by
      exact (ht.map _).below
    have he := hw.dependent (hB.rational hy (-t))
    rw [show A + (t:ℝ) • B + ((-t : ℚ) : ℝ) • B = A by push_cast; module] at he
    exact he

end ThreeSensors.Asymp.Series
