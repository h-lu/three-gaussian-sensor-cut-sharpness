module

public import Solution.ThinFinite
public import Solution.StableMeet

/-! Stable refinement retaining the full normalized entropy of a fixed
linear observation. The finite choice depends measurably on the label. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
namespace ThreeSensors.Asymp

theorem MeasRelation.transform {I Ω : Type} [Finite I] [MeasurableSpace Ω]
    {L : Ω → Setoid I} (h : MeasRelation L) (f : Setoid I → Setoid I) :
    MeasRelation (fun ω => f (L ω)) := by
  let : MeasurableSpace (Setoid I) := ⊤
  intro a b
  exact h.eval f (t := {P : Setoid I | P a b}) (by trivial)

namespace Series
variable {s : World} {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (X : Series s E)

theorem instability_val :
    s.Val (fun i ω => FD.instability (X.X i) (X.lab.rel i ω))
      ((X.plus X).ent - X.ent) := (X.plus X).val.sub X.val

theorem penalty_zero (h : X.Stable) :
    s.Val (fun i ω => FD.penalty (X.X i) (X.lab.rel i ω)) 0 := by
  have ht := (World.Val.const s (log 3)).add
    ((X.instability_val.mul 2).add (World.Val.const s (4 * log 2)))
  rw [h.eq,sub_self,mul_zero,zero_add,zero_add] at ht
  exact ht

variable {X}

theorem Stable.thin_label (h : X.Stable) (f : E →ₗ[ℝ] F) :
    ∃ R : Label X.sample, R ≤ X.lab ∧ (X.tagged R).Stable ∧
      (X.tagged R).ent = (X.map f).ent ∧ ((X.tagged R).map f).ent = (X.map f).ent := by
  let S := (X.map f).value
  let P := X.value
  let L := X.lab
  choose r hr using fun i (K : Setoid (X.sample.I i)) =>
    FD.thin_partition (X.X i) K (Setoid.ker (fun x => f (X.X i x)))
      (fun _ _ e => congrArg f e)
  let R : Label X.sample := ⟨fun i ω => r i (L.rel i ω),
    fun i => (L.meas i).transform (r i)⟩
  have he (i ω) : FD.Retains (X.X i) (L.rel i ω) (S.rel i ω) (R.rel i ω) :=
    hr i (L.rel i ω)
  have hl : R ≤ L := fun i ω => (he i ω).finer
  have hp := (X.given f).penalty_zero (h.given f)
  have h₁ : P.h (S ⊓ R) = 0 :=
    le_antisymm ((P.val (S ⊓ R)).le hp (fun i ω => (he i ω).resolves)) (Label.nonneg _ _)
  have h₂ : S.h L ≤ S.h R + 0 + 0 :=
    (S.val L).le (((S.val R).add hp).add (World.Val.const _ (log 4)))
      (fun i ω => (he i ω).retains)
  have h₃ := (X.tagged R).instability_val.le (X.instability_val.add (World.Val.const _ (log 4)))
    (fun i ω => (he i ω).sum)
  rw [h.eq,sub_self,add_zero] at h₃
  have hs : (X.tagged R).Stable := below_of_le (sub_nonpos.mp h₃)
  have hc : S.h R = S.h L := le_antisymm (S.h_mono hl) (by linarith)
  have hu : S.h R + P.h (S ⊓ R) = P.h R :=
    Label.add_eq (fun _ _ _ _ e => congrArg f e.1)
  refine ⟨R,hl,hs,?_,hc⟩
  change P.h R = S.h L
  rw [← hu,h₁,add_zero,hc]

theorem Stable.thin (h : X.Stable) (f : E →ₗ[ℝ] F) :
    ∃ T : Series s E, T.Stable ∧ T.Below X ∧ T.ent = (X.map f).ent ∧
      (T.map f).ent = (X.map f).ent := by
  obtain ⟨R,hl,hs,he,he'⟩ := h.thin_label f
  exact ⟨_,hs,h.tagged hl,he,he'⟩

end Series
end ThreeSensors.Asymp
