module

public import Solution.ListNoise
public import Solution.PackMap

/-! A difference from a fresh unlabeled input carries the entropy of
any recovered label in addition to that of the independent noise. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp

namespace Label
variable {s : World} {U V : Sample s} {J : Type}

theorem bundle_zero {L : Label U} (P : J → Label U) (S : Finset J)
    (h : ∀ j ∈ S, (P j).h L = 0) : (bundle P S).h L = 0 :=
  le_antisymm ((bundle_subadd P L S).trans (Finset.sum_nonpos fun j hj => (h j hj).le))
    (nonneg _ _)

theorem bundle_left (P : J → Label U) (S : Finset J) (V : Sample s) :
    (bundle P S).left V = bundle (fun j => (P j).left V) S := by
  apply ext
  intro i ω t u
  refine (Iff.trans (show ((bundle P S).left V).rel i ω t u ↔
      (bundle P S).rel i ω t.1 u.1 from ⟨And.left,fun e => ⟨e,trivial⟩⟩) ?_)
  rw [bundle_rel,bundle_rel]
  exact forall_congr' fun _ => forall_congr' fun _ => ⟨fun e => ⟨e,trivial⟩,And.left⟩

theorem from_noise (D : Label (U.prod V)) (L : Label U) (K : Label V)
    (hd : (L.left V).h (D ⊓ right U K) = 0) :
    L.H + D.h ((⊥ : Label U).prod K) ≤ D.h (right U K) := by
  have he := D.compare (L.left V) (right U K)
  rw [hd,sub_zero,left_right,right,left_h,h_top] at he
  exact (add_le_add le_rfl (D.h_mono (prod_mono (bot_le (a := L)) (le_refl K)))).trans_eq
    (by rw [← he,sub_add_cancel]; rfl)

end Label

namespace Series
variable {s : World} {E : Type} [AddCommGroup E] [Module ℝ E] (X W : Series s E)

theorem diff_value : (X.plus W.neg).value =
    Label.ker (U := X.sample.prod W.sample) (fun i p => X.X i p.1 - W.X i p.2) := by
  apply Label.ext
  intro i ω t u
  change X.X i t.1 + - W.X i t.2 = X.X i u.1 + - W.X i u.2 ↔ _ - _ = _ - _
  simp only [sub_eq_add_neg]

theorem noise_lower (hx : X.lab = ⊤) (L : Label X.sample)
    (hd : (L.left W.sample).h ((X.plus W.neg).value ⊓ Label.right X.sample W.lab) = 0) :
    L.H + W.ent ≤ (X.plus W.neg).ent := by
  have hh : (X.plus W.neg).lab = Label.right X.sample W.lab := by
    change X.lab.prod W.lab = _
    rw [hx]
    rfl
  change L.H + W.ent ≤ (X.plus W.neg).value.h (X.plus W.neg).lab
  rw [hh]
  refine le_trans (add_le_add le_rfl ?_) (Label.from_noise _ L W.lab hd)
  rw [diff_value]
  have he := Label.h_le_of (L := (⊥ : Label X.sample).prod W.lab)
    (P := Label.ker (U := X.sample.prod W.sample) (fun i p => X.X i p.1 - W.X i p.2))
    (Q := Label.right X.sample W.value) (by
      intro i ω t u h
      refine ⟨trivial,?_⟩
      have hz : X.X i t.1 - W.X i t.2 = X.X i u.1 - W.X i u.2 := h.1
      rw [show t.1 = u.1 from h.2.1] at hz
      exact sub_right_injective hz)
  rw [Label.right_h] at he
  exact he

end Series
end ThreeSensors.Asymp
