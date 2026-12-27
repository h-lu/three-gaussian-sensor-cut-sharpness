module

public import Solution.ActiveShift

/-! Entropy of the actual words on a kernel sample. The conditional
formula includes all observations of the quotient by the active space. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors

namespace Model
variable (M : Model) (a : Triple)

def core := M.F.ker ⊓ M.active a

def extra (R : Submodule ℝ M.X) := (M.active a).mkQ.comp R.subtype

theorem rank_extra (R : Submodule ℝ M.X) (hn : M.core a ≤ R) (hk : R ≤ M.F.ker) :
    finrank ℝ (M.extra a R).range + finrank ℝ (M.core a) = finrank ℝ R := by
  have he : R ⊓ M.active a = M.core a :=
    le_antisymm (inf_le_inf_right _ hk) (le_inf hn inf_le_right)
  rw [extra,LinearMap.range_comp,Submodule.range_subtype]
  have h := rank_on (M.active a).mkQ R
  rwa [Submodule.ker_mkQ,he] at h

end Model

namespace Asymp
open Series

theorem Series.full_injective (s : World) (E : Type) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (i : Stage) : Function.Injective ((full s E).X i) :=
  (coordEquiv E).injective.comp (s.point_injective _ _)

theorem Label.h_decoded {s : World} {U : Sample s} {L T : Label U}
    (A : Label U) (h : T.h L = 0) :
    L.h (A ⊓ T) = L.h A - T.h A := by
  have he := le_antisymm ((T.h_mono (show L ⊓ A ≤ L from inf_le_left)).trans_eq h)
    (Label.nonneg _ _)
  have ht := L.compare T A
  rw [he,inf_comm T A] at ht
  linarith

namespace Setting
variable {M : Model} {a : Triple} (P : Setting M a) (R : Submodule ℝ M.X)

include P in
theorem active_section :
    ∃ g : Vec M.s →ₗ[ℝ] M.X, (∀ v, g v ∈ M.active a) ∧ ∀ v, M.F (g v) = v := by
  obtain ⟨g,hg,h⟩ := lift_on M.F (M.active a)
  exact ⟨g,hg,fun v => h v (by rw [P.active_onto]; trivial)⟩

set_option maxHeartbeats 600000 in
theorem kernel_words (hn : M.core a ≤ R) (hk : R ≤ M.F.ker)
    (A : Label (full P.W R).sample)
    (ha : (full P.W R).obs (M.extra a R) ≤ A)
    (hi : ∀ w, P.shift w A = A) :
    (P.reports (full P.W R) R.subtype Finset.univ).h A =
      (∑ j, a j) - M.s := by
  obtain ⟨g,hg,h⟩ := P.active_section
  let X := full P.W R
  let Y := full P.W (Vec M.s)
  let Z := X.prod Y
  let L := R.subtype.coprod g
  have hl : M.active a ≤ L.range := by
    intro x hx
    have hx' : x - g (M.F x) ∈ R := hn ⟨LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self]),
      (M.active a).sub_mem hx (hg _)⟩
    exact ⟨(⟨_,hx'⟩, M.F x),sub_add_cancel _ _⟩
  have hz : Z.ent = finrank ℝ (R × Vec M.s) := by
    let : Free ℝ R := Free.of_divisionRing ℝ R
    rw [ent_prod,finrank_prod,Nat.cast_add,ent_full,ent_full]
  have hp : Z.obs ((M.active a).mkQ.comp L) ≤ A.left Y.sample := by
    intro i ω t u e
    refine ⟨ha i ω ?_,trivial⟩
    have he (x : R × Vec M.s) : (M.active a).mkQ (L x) = M.extra a R x.1 := by
      change (M.active a).mkQ (x.1.val + g x.2) = _
      rw [map_add,show (M.active a).mkQ (g x.2) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr (hg _),add_zero]
      rfl
    exact (he (Z.X i t)).symm.trans (Eq.trans e (he (Z.X i u)))
  have hb : Z.obs (M.F.comp L) = Label.right X.sample (⊥ : Label Y.sample) := by
    apply Label.ext
    intro i ω t u
    have he (x : R × Vec M.s) : M.F (L x) = x.2 := by
      change M.F (x.1.val + g x.2) = _
      rw [map_add,h,LinearMap.mem_ker.mp (hk x.1.property),zero_add]
    change M.F (L (Z.X i t)) = M.F (L (Z.X i u)) ↔ True ∧ t.2 = u.2
    rw [he,he,true_and]
    exact (full_injective P.W (Vec M.s) i).eq_iff
  have hs := P.saturated Z L hz hl hp Finset.univ
  have hd := P.reports_decode Z L
  rw [hb] at hd
  have hm : (Label.right X.sample (⊥ : Label Y.sample)).h (A.left Y.sample) = M.s := by
    rw [Label.left,Label.right,Label.h_prod,Label.top_h,zero_add,Label.h_top]
    rw [show (⊥ : Label Y.sample).H = finrank ℝ (Vec M.s) from
      Label.H_cube P.W (finrank ℝ (Vec M.s)),finrank_vec]
  have hc := Label.h_decoded (A.left Y.sample)
    (L := P.reports Z L Finset.univ) (T := Label.right X.sample (⊥ : Label Y.sample)) hd
  erw [hs,hm,Label.left_right] at hc
  have he : (P.reports Z L Finset.univ).h (A.prod (⊥ : Label Y.sample)) =
      (P.reports X R.subtype Finset.univ).h A :=
    P.words_sum (x := fun i t => R.subtype (X.X i t)) (y := fun i t => g (Y.X i t))
      (Y.ctrl.map g).small _ A hi
  exact he.symm.trans hc

end Setting
end Asymp
end ThreeSensors
