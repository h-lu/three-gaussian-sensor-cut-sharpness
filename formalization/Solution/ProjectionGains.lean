module

public import Solution.Deficit

/-! Projecting after the extra readings have been supplied. Combining
the active difference and the full local draws before applying DA lets us
use the fiber bound with the entire support as its kernel. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors
namespace Model
variable (M : Model) (a : Triple)

def outsideLocal (j : Sensor) := (M.visible a j).mkQ

def outsideMap := Asymp.Series.byCoord (M.outsideLocal a)

theorem proj_le_space (J : Finset Sensor) (i : Sensor) (hi : i ∈ J) :
    ((M.D.comp M.A).comp (LinearMap.single ℝ (fun i => Vec (M.m i)) i)).range ≤
      (M.spaceSum J).map M.D := by
  have h : M.U i ≤ M.spaceSum J := le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  exact fun _ ⟨v,e⟩ => ⟨_,h (LinearMap.mem_range_self (M.localA i) v),e⟩

end Model

namespace Asymp
open Series
variable {M : Model} {a : Triple} {P : Setting M a}
  {R : Finset (Submodule ℝ M.X)} (L : ∀ j, P.Lists j R)

abbrev Locals (P : Setting M a) := ∀ j, Series P.W (Vec (M.m j))

structure Wide (W : Locals P) : Prop where
  stable : ∀ j, (W j).Stable
  contains : ∀ j, (L j).Z.Below (W j)
  dim : ∀ j, (W j).ent + a j + Setting.deficit L j = M.m j
  outside : ∀ j, ((W j).map (M.outsideLocal a j)).ent + finrank ℝ (M.visible a j) = M.m j
  common : ((pack W).map M.A).ent + finrank ℝ M.X ≤ (pack W).ent + ∑ j, a j

namespace Setting
variable {L} {W : Locals P}

theorem noise_vanish (L : ∀ j, P.Lists j R) (S : Finset Sensor) :
    ((localNoise L S).map (M.outsideMap a)).ent = 0 := by
  apply zero_image
  intro i t
  funext j
  exact (Submodule.Quotient.mk_eq_zero _).mpr (noise_mem L S j i t)

theorem noise_projection (h : Wide L W) (J : Finset Sensor) :
    (((pack W).plus (localNoise L Jᶜ)).map (M.D.comp M.A)).Below
      (((pack W).map (M.D.comp M.A)).plus (grid P.W ((M.spaceSum J).map M.D))) := by
  let f := M.D.comp M.A
  let Y := ((pack W).map f).plus (grid P.W ((M.spaceSum J).map M.D))
  have hs := (pack_stable W h.stable).map f
  have hy : Y.Stable := hs.plus (grid_stable _ _)
  have hb : (P.base.map f).ent = 0 :=
    P.base.zero_image (fun i t => (M.D_A_eq_zero_iff _).mpr (P.base_mem i t))
  have ht : ((pack (mixedGrid L Jᶜ)).map f).Below Y := by
    apply pack_project f J _ _ (M.proj_le_space J)
    intro i hi
    rw [mixedGrid,ite_eq_left (Finset.mem_compl.mpr hi)]
    exact h.contains _
  have hn : ((pack (mixedGrid L Jᶜ)).neg.map f).Below Y := by
    have he := (ht.map (-LinearMap.id)).trans hy.neg.1
    rw [map_map] at he
    rw [neg,map_map]
    have heq : f.comp (-LinearMap.id) = (-LinearMap.id).comp f := by
      apply LinearMap.ext
      intro x
      simp
    rw [heq]
    exact he
  rw [map_plus,localNoise,map_plus]
  exact (hs.left _).plus ((below_of_zero hb Y).plus hn)

theorem entropy_balance (h : Wide L W) :
    (pack W).ent + (∑ j, a j) + ∑ j, deficit L j =
      ((pack W).map (M.outsideMap a)).ent + ∑ j, (finrank ℝ (M.visible a j) : ℝ) := by
  rw [pack_ent,Model.outsideMap,pack_byCoord,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => (h.dim j).trans (h.outside j).symm

theorem projection_gain (h : Wide L W) (J : Finset Sensor) :
    ((pack W).map M.A).ent + ∑ j ∈ J, deficit L j ≤
    (((pack W).map (M.D.comp M.A)).plus (grid P.W ((M.spaceSum J).map M.D))).ent := by
  have hl := (pack W).lower_sum (localNoise L Jᶜ) (M.outsideMap a)
  rw [noise_vanish,add_zero] at hl
  have hf := ((pack W).plus (localNoise L Jᶜ)).fiber (M.D.comp M.A)
  rw [M.ker_DA] at hf
  have he := entropy_balance h
  rw [← Finset.sum_add_sum_compl J (deficit L)] at he
  linarith only [he,hl,hf,(noise_projection h J).mono,noise_gain L Jᶜ,h.common]

end Setting
end Asymp
end ThreeSensors
