module

public import Solution.ConditionalRank
public import Solution.Decode

/-! Tight cuts supply their full target rank even after conditioning
on observations that leave the variations of those cuts available. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors

namespace Model
variable (M : Model) (a : Triple)

def active : Submodule ℝ M.X := ⨆ S, ⨆ _ : M.tight a S, M.variations S

theorem le_active {S : Finset Sensor} (h : M.tight a S) : M.variations S ≤ M.active a :=
  le_iSup_of_le S (le_iSup_of_le h le_rfl)

def visible (j : Sensor) := (M.active a).map (M.reading j)

end Model

namespace Asymp.Setting
variable {M : Model} {a : Triple} (P : Setting M a)
  {E G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup G] [Module ℝ G]
  (X : Series P.W E) (L : E →ₗ[ℝ] M.X)

def reports (S : Finset Sensor) : Label X.sample := P.words (fun i t => L (X.X i t)) S

theorem reports_bound (S : Finset Sensor) (A : Label X.sample) :
    (P.reports X L S).h A ≤ ∑ j ∈ S, a j := P.words_bound (X.ctrl.map L).small _ _

theorem reports_decode :
    (X.obs (M.F.comp L)).h (P.reports X L Finset.univ) = 0 :=
  P.decode (X.ctrl.map L)

theorem reports_outside (S : Finset Sensor) :
    X.obs ((M.variations S).mkQ.comp L) ≤ P.reports X L Sᶜ := by
  apply Label.le_bundle
  intro j hj
  refine le_trans (X.obs_of_ker (g := (M.reading j).comp L) ?_) (P.word_of_equal _ _)
  rw [LinearMap.ker_comp,Submodule.ker_mkQ]
  intro x hx
  exact (M.mem_variations_iff S (L x)).mp hx j (Finset.mem_compl.mp hj)

variable [FiniteDimensional ℝ E]

theorem reports_lower (hx : X.ent = finrank ℝ E) (S : Finset Sensor)
    {A : Label X.sample} (ha : X.obs ((M.variations S).mkQ.comp L) ≤ A) :
    (finrank ℝ ((L.range ⊓ M.variations S : Submodule ℝ M.X).map M.F) : ℝ) ≤
      (P.reports X L S).h (P.reports X L Sᶜ ⊓ A) := by
  let g := (M.variations S).mkQ.comp L
  have hr := X.h_rank hx (M.F.comp L) g
  unfold g at hr
  rw [LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.map_comp,Submodule.map_comap_eq] at hr
  rw [← hr]
  have hh := Label.triangle (X.obs (M.F.comp L)) (P.reports X L S) (X.obs g)
  have hm : P.reports X L S ⊓ X.obs g ≤ P.reports X L Finset.univ := by
    unfold reports
    rw [P.words_compl _ S]
    exact inf_le_inf_left _ (P.reports_outside X L S)
  apply hh.trans
  have he := Label.h_mono (X.obs (M.F.comp L)) hm
  rw [P.reports_decode] at he
  exact add_le_of_le_of_nonpos (Label.h_mono _ (le_inf (P.reports_outside X L S) ha)) he

theorem saturated (hx : X.ent = finrank ℝ E) (hl : M.active a ≤ L.range)
    {A : Label X.sample} (ha : X.obs ((M.active a).mkQ.comp L) ≤ A)
    (T : Finset Sensor) : (P.reports X L T).h A = ∑ j ∈ T, a j := by
  apply Label.tight_cover _ _ (P.word_bound (X.ctrl.map L).small)
  intro j
  obtain ⟨S,hj,hs⟩ := P.cover j
  have hv := M.le_active a hs
  have hk : X.obs ((M.variations S).mkQ.comp L) ≤ A := by
    apply (X.obs_of_ker _).trans ha
    rw [LinearMap.ker_comp,LinearMap.ker_comp,Submodule.ker_mkQ,Submodule.ker_mkQ]
    exact Submodule.comap_mono hv
  have hb := P.reports_lower X L hx S hk
  rw [inf_eq_right.mpr (hv.trans hl)] at hb
  exact ⟨S,hj,hs.le.trans hb⟩

theorem saturated_linear (hx : X.ent = finrank ℝ E) (hl : M.active a ≤ L.range)
    (C : M.X →ₗ[ℝ] G) (hc : M.active a ≤ C.ker)
    (T : Finset Sensor) : (P.reports X L T).h (X.obs (C.comp L)) = ∑ j ∈ T, a j := by
  apply P.saturated X L hx hl
  apply X.obs_of_ker
  rw [LinearMap.ker_comp,LinearMap.ker_comp,Submodule.ker_mkQ]
  exact Submodule.comap_mono hc

include P in
theorem active_onto : (M.active a).map M.F = ⊤ := by
  let Z := Series.full P.W M.X
  let C := ((M.active a).map M.F).mkQ.comp M.F
  let L := LinearMap.id (R := ℝ) (M := M.X)
  have hz : Z.ent = finrank ℝ M.X := Series.ent_full _ _
  have hl : M.active a ≤ L.range := by simp [L]
  have hc : M.active a ≤ C.ker := by
    unfold C
    rw [LinearMap.ker_comp,Submodule.ker_mkQ]
    exact Submodule.le_comap_map _ _
  have hs := P.saturated_linear Z L hz hl C hc Finset.univ
  have ht := P.saturated Z L hz hl (A := ⊤) le_top Finset.univ
  have hh := Label.h_anti (P.reports Z L Finset.univ)
    (Z.obs_comp (M.F.comp L) ((M.active a).map M.F).mkQ)
  rw [P.reports_decode] at hh
  have hq : (Z.obs (C.comp L)).h (P.reports Z L Finset.univ) ≤ 0 := hh
  have he := Label.compare (P.reports Z L Finset.univ) (Z.obs (C.comp L)) ⊤
  rw [inf_top_eq,inf_top_eq,hs,ht,Label.h_top,Z.H_rank hz] at he
  have hb : finrank ℝ (C.comp L).range = 0 := by
    exact_mod_cast le_antisymm (show (finrank ℝ (C.comp L).range : ℝ) ≤ 0 by linarith)
      (Nat.cast_nonneg _)
  have hk := LinearMap.range_le_ker_iff.mpr
    (show ((M.active a).map M.F).mkQ.comp M.F = 0 from
      LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hb))
  rw [Submodule.ker_mkQ,LinearMap.range_eq_top.mpr P.valid.2.2.2.2.2] at hk
  exact top_unique hk

end Asymp.Setting
end ThreeSensors
