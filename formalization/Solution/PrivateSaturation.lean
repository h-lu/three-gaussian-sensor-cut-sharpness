module

public import Solution.PrivateShifts
public import Solution.Saturation

/-! The three singleton words spend their entire budgets on the
private perturbations even after the test point is revealed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp.Setting
variable {M : Model} {a : Triple} (P : Setting M a)
    {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {J : E →ₗ[ℝ] M.X} (D : M.PrivateTest J)
    (X : Series P.W (M.Test E))

theorem private_supply (hx : X.ent = finrank ℝ (M.Test E)) (j : Sensor) :
    (M.cutRank {j} : ℝ) ≤ (P.reports X D.L {j}).h
      (P.reports X D.L {j}ᶜ ⊓ X.obs M.testPoint) := by
  let A := (M.variations {j}).mkQ.comp D.L
  let g := A.prod M.testPoint
  have hr := X.h_rank hx (M.F.comp D.L) g
  have hi : M.privateImage j ≤ g.ker.map (M.F.comp D.L) := by
    intro v hv
    obtain ⟨x,he,hm,hf⟩ := D.vary j v hv
    exact ⟨x,LinearMap.mem_ker.mpr (Prod.ext
      ((Submodule.Quotient.mk_eq_zero _).mpr hm) he),hf⟩
  have h₀ : (M.cutRank {j} : ℝ) ≤ (X.obs (M.F.comp D.L)).h (X.obs g) := by
    rw [hr]
    exact Nat.cast_le.mpr (Submodule.finrank_mono hi)
  have hl : X.obs g ≤ P.reports X D.L {j}ᶜ ⊓ X.obs M.testPoint := by
    rw [show g = A.prod M.testPoint from rfl,X.obs_pair]
    exact inf_le_inf_right _ (P.reports_outside X D.L {j})
  have hh : P.reports X D.L {j} ⊓ X.obs g ≤ P.reports X D.L Finset.univ := by
    unfold reports
    rw [P.words_compl _ {j}]
    exact inf_le_inf_left _ (hl.trans inf_le_left)
  have hd := Label.h_mono (X.obs (M.F.comp D.L)) hh
  rw [P.reports_decode] at hd
  exact h₀.trans ((Label.triangle _ (P.reports X D.L {j}) _).trans
    (add_le_of_le_of_nonpos (Label.h_mono _ hl) hd))

theorem private_saturated (hx : X.ent = finrank ℝ (M.Test E))
    (hs : ∀ j, M.tight a {j}) (S : Finset Sensor) :
    (P.reports X D.L S).h (X.obs M.testPoint) = ∑ j ∈ S, a j := by
  apply Label.tight_cover _ _ (P.word_bound (X.ctrl.map D.L).small)
  exact fun j => ⟨{j},Finset.mem_singleton_self _,(hs j).le.trans (P.private_supply D X hx j)⟩

theorem private_full (hx : X.ent = finrank ℝ (M.Test E)) (hs : ∀ j, M.tight a {j}) :
    (X.obs M.testPoint).h (P.reports X D.L Finset.univ) = finrank ℝ E := by
  let W := P.reports X D.L Finset.univ
  let T := X.obs M.testPoint
  have ht : T.H = finrank ℝ E := by
    rw [show T = X.obs M.testPoint from rfl,X.H_rank hx,
      LinearMap.range_eq_top.mpr (show Function.Surjective (M.testPoint (E := E)) from
        fun x => ⟨(0,x),rfl⟩),finrank_top]
  have hh : W.h T = ∑ j, a j := P.private_saturated D X hx hs _
  have hb : W.H ≤ ∑ j, a j := P.reports_bound X D.L _ ⊤
  have h := W.compare T ⊤
  rw [inf_top_eq,inf_top_eq,Label.h_top,Label.h_top,ht,hh] at h
  change T.h W = _
  linarith only [h,hb,show W.h T ≤ W.H from W.h_le_H _,hh]

end ThreeSensors.Asymp.Setting
