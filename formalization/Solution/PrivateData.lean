module

public import Solution.PrivateSaturation

/-! A full-entropy test point with a common label. Each private target
value is recoverable from that label and a single reading. The residual
of the target is included in the label itself. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
variable {M : Model} {a : Triple} {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {J : E →ₗ[ℝ] M.X}

structure PrivateData (s : World) (J : E →ₗ[ℝ] M.X) where
  T : Series s E
  full : T.ent = finrank ℝ E
  b : Sensor → ∀ i, T.sample.I i → Vec M.s
  mem : ∀ j i t, b j i t ∈ M.privateImage j
  recover : ∀ j, (Label.ker (b j)).h (T.obs ((M.reading j).comp J) ⊓ T.lab) = 0
  residual : ∀ i ω t u, T.lab.rel i ω t u →
    M.F (J (T.X i t)) - ∑ j, b j i t = M.F (J (T.X i u)) - ∑ j, b j i u

namespace Setting
variable (P : Setting M a) (D : M.PrivateTest J) (X : Series P.W (M.Test E))

theorem pad_recover (hx : X.ent = finrank ℝ (M.Test E))
    (hs : ∀ j, M.tight a {j}) (j : Sensor) :
    (X.obs (M.padVal j)).h (X.obs (((M.reading j).comp J).comp M.testPoint) ⊓
      P.reports X D.L Finset.univ) = 0 := by
  let Y := X.obs (M.padVal j)
  let W := P.reports X D.L {j}
  let A := X.obs (((M.reading j).comp J).comp M.testPoint)
  have h : Y ⊓ A ≤ W := by
    intro i ω t u e
    apply (P.words_rel (fun i t => D.L (X.X i t)) {j} i ω t u).mpr
    intro k hk
    rw [Finset.mem_singleton.mp hk]
    exact Model.same_local j (D.local_eq j _ _ e.2 e.1)
  have hl : Y.H ≤ a j := by
    have hm : (M.padVal (E := E) j).range ≤ M.privateImage j := by
      rintro _ ⟨x,rfl⟩
      exact (x.1 j).property
    have hd := hs j
    rw [Model.tight,Finset.sum_singleton] at hd
    rw [show Y = X.obs (M.padVal j) from rfl,X.H_rank hx,hd]
    exact Nat.cast_le.mpr (Submodule.finrank_mono hm)
  have hh : a j ≤ W.h A := by
    have he := P.private_saturated D X hx hs {j}
    rw [Finset.sum_singleton] at he
    exact he.ge.trans (Label.h_mono _ (X.obs_comp _ _))
  have hk : Y.h (W ⊓ A) = 0 := by
    have hi := Label.add_eq h
    exact le_antisymm (by linarith only [hh,hl,Y.h_le_H A,hi]) (Label.nonneg _ _)
  have hw : P.reports X D.L Finset.univ ≤ W := by
    unfold W reports
    rw [P.words_compl _ {j}]
    exact inf_le_left
  have ha := inf_le_inf_left A hw
  rw [inf_comm W] at hk
  exact le_antisymm ((Label.h_mono _ ha).trans_eq hk) (Label.nonneg _ _)

theorem private_data (hs : ∀ j, M.tight a {j}) (J : E →ₗ[ℝ] M.X) :
    Nonempty (PrivateData P.W J) := by
  obtain ⟨D⟩ := M.privateTest J
  let X := Series.full P.W (M.Test E)
  have hx : X.ent = finrank ℝ (M.Test E) := Series.ent_full _ _
  let W := P.reports X D.L Finset.univ
  let F := X.obs (M.F.comp D.L)
  let T := (X.map M.testPoint).tagged (W ⊓ F)
  refine ⟨T,?_,fun j i t => M.padVal j (X.X i t),fun j i t => ((X.X i t).1 j).property,
    fun j => ?_,?_⟩
  · change (X.obs M.testPoint).h (W ⊓ F) = _
    rw [inf_comm W F]
    have he := (X.obs M.testPoint).compare F W
    have hz : F.h W = 0 := P.reports_decode _ _
    have hh : F.h (X.obs M.testPoint ⊓ W) = 0 := le_antisymm
      ((F.h_mono inf_le_right).trans_eq hz) (Label.nonneg _ _)
    rw [hz,hh,sub_self] at he
    exact (sub_eq_zero.mp he).symm.trans (P.private_full D X hx hs)
  · have he := P.pad_recover D X hx hs j
    let Q := X.obs (((M.reading j).comp J).comp M.testPoint)
    have hl : Q ⊓ (W ⊓ F) ≤ Q ⊓ W := inf_le_inf_left _ inf_le_left
    exact le_antisymm ((Label.h_mono (X.obs (M.padVal j)) hl).trans_eq he) (Label.nonneg _ _)
  · intro i ω t u h
    exact (D.target (X.X i t)).symm.trans (Eq.trans h.2 (D.target (X.X i u)))

end Setting
end ThreeSensors.Asymp
