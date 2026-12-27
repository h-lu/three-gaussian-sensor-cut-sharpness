module

public import Solution.BlockRank
public import Solution.StableLift

/-! A single stable lift for an entire shared block, with every hidden
sensor constrained at the same time. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
open Series

variable {M : Model} {a : Triple} {P : Setting M a}
  {Z : Locals P} {R : Submodule ℝ M.X}

structure LocalInputs (Z : Locals P) : Prop where
  stable : ∀ j, (Z j).Stable
  mem : ∀ j i t, (Z j).X i t ∈ M.visible a j

def Compatible (Z : Locals P) (R : Submodule ℝ M.X) : Prop :=
  ∀ j, R ≤ M.hidden a j → (P.kernelLocal j R).Below (Z j)

structure Lift (Z : Locals P) (R : Submodule ℝ M.X) where
  T : Series P.W R
  stable : T.Stable
  ent : T.ent = finrank ℝ (M.extra a R).range
  quotient : (T.map (M.extra a R)).ent = finrank ℝ (M.extra a R).range
  inside : ∀ j, R ≤ M.hidden a j → (T.map (Setting.component j R)).Below (Z j)

theorem LocalInputs.lift (h : LocalInputs Z) (hn : M.core a ≤ R)
    (hk : R ≤ M.F.ker) (hc : Compatible Z R) : Nonempty (Lift Z R) := by
  classical
  let g (j : Sensor) := if R ≤ M.hidden a j then Setting.component j R else 0
  let G : R →ₗ[ℝ] Readings M.m := LinearMap.pi g
  have hs := pack_stable Z h.stable
  have hp : ((P.kernelTag R).map G).Below (pack Z) := by
    apply below_pack (E := fun j => Vec (M.m j)) Z (T := (P.kernelTag R).map G)
    intro j
    change ((P.kernelTag R).map (g j)).Below (Z j)
    unfold g
    split
    · exact hc j ‹_›
    · exact below_of_zero ((P.kernelTag R).map_zero _) _
  obtain ⟨T,ht,hg,he,hf⟩ := stable_lift (X := P.kernelTag R) (Z := pack Z) hs (M.extra a R) G hp (P.kernel_rank R hn hk)
  refine ⟨T,ht,he,hf,fun j hj => ?_⟩
  have hb : (T.map (g j)).Below (Z j) :=
    (hg.map (coord (fun j => Vec (M.m j)) j)).trans (pack_coord Z h.stable j)
  rwa [show g j = Setting.component j R from ite_eq_left hj] at hb

namespace Series

/-- A full new observation modulo the old support contributes its
entire entropy to an independent sum. -/
theorem plus_block {s : World} {E F G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (X : Series s E) (Y : Series s F) (L : Submodule ℝ E) (g : F →ₗ[ℝ] E)
    (f : F →ₗ[ℝ] G) (hl : ∀ i t, X.X i t ∈ L)
    (hf : (Y.map f).ent = Y.ent) (hg : ∀ v, g v ∈ L → f v = 0) :
    (X.plus (Y.map g)).ent = X.ent + Y.ent := by
  have h₁ := (Y.map g).lower_sum X L.mkQ
  have hz : (X.map L.mkQ).ent = 0 :=
    X.zero_image fun i t => (Submodule.Quotient.mk_eq_zero _).mpr (hl i t)
  rw [hz,add_zero,plus_comm,map_map] at h₁
  have h₂ := Y.observe_le (f := L.mkQ.comp g) (g := f)
    (fun v h => hg v ((Submodule.Quotient.mk_eq_zero _).mp h))
  rw [hf] at h₂
  exact le_antisymm ((X.plus_le _).trans (add_le_add le_rfl (Y.ent_map_le g)))
    (by linarith only [h₁,h₂])

end Series
end ThreeSensors.Asymp
