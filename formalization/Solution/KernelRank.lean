module

public import Solution.KernelTags

/-! Full entropy of the extra coordinates given the actual words. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
open Series
namespace Setting
variable {M : Model} {a : Triple} (P : Setting M a) (R : Submodule ℝ M.X)

def kernelTag : Series P.W R := (full P.W R).tagged
  (P.reports (full P.W R) R.subtype Finset.univ)

theorem kernel_ent (hn : M.core a ≤ R) (hk : R ≤ M.F.ker) :
    (P.kernelTag R).ent = finrank ℝ R + (M.s : ℝ) - ∑ j, a j := by
  let X := full P.W R
  let A := P.reports X R.subtype Finset.univ
  have ht : X.value.H = finrank ℝ R := ent_full P.W R
  have ha : X.value ≤ A := by
    intro i ω t u e
    have : t = u := full_injective P.W R i e
    subst u
    exact Setoid.refl' _ _
  have hw : A.H = (∑ j, a j) - M.s := P.kernel_words R hn hk ⊤ le_top (P.shift_top)
  change X.value.h A = _
  rw [Label.h_eq,inf_eq_left.mpr ha,ht,hw]
  ring

theorem kernel_rank (hn : M.core a ≤ R) (hk : R ≤ M.F.ker) :
    ((P.kernelTag R).map (M.extra a R)).ent = finrank ℝ (M.extra a R).range := by
  let X := full P.W R
  let A := P.reports X R.subtype Finset.univ
  let T := X.obs (M.extra a R)
  have hr : T.H = finrank ℝ (M.extra a R).range := X.H_rank (ent_full _ _) _
  have hw : A.H = (∑ j, a j) - M.s := P.kernel_words R hn hk ⊤ le_top (P.shift_top)
  have hc : A.h T = (∑ j, a j) - M.s := P.kernel_words R hn hk T le_rfl (fun _ => rfl)
  have hd := Label.compare A T ⊤
  change T.h A = _
  rw [inf_top_eq,inf_top_eq,Label.h_top,Label.h_top,hr,hw,hc] at hd
  linarith

end Setting
end ThreeSensors.Asymp
