module

public import Solution.PairedObservation

/-! Two tests with the same third reading have a common third
contribution. This gives the full converse under three tight singletons. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors
variable {M : Model} {a : Triple}

namespace Asymp.Setting
open PrivateData
variable (P : Setting M a)
include P

theorem matching (hs : ∀ j, M.tight a {j}) : M.Match := by
  intro x y hx hy he
  let J := (LinearMap.toSpanSingleton ℝ M.X x).coprod (LinearMap.toSpanSingleton ℝ M.X y)
  have hj (p : ℝ × ℝ) : J p = p.1 • x + p.2 • y := rfl
  obtain ⟨D⟩ := P.private_data hs J
  have hq (p r) (h : addForm p = addForm r) : M.reading 2 (J p) = M.reading 2 (J r) := by
    simp only [hj,map_add,map_smul,he,← add_smul,← addForm_apply,h]
  have h₁ : (D.deviation x 1).h D.T.lab = 0 := by
    apply D.deviation_both x 0 1 (LinearMap.snd ℝ ℝ ℝ) _ hq
    · intro p r h
      simp only [hj,map_add,map_smul,hx,zero_add,smul_zero,show p.2 = r.2 from h]
    · exact Fin.sum_univ_three
    · intro p r h
      simp only [hj,map_add,map_smul,addForm_apply,add_smul,show p.2 = r.2 from h,
        add_sub_add_left_eq_sub]
    · intro p r h
      have h₁ : p.1 + p.2 = r.1 + r.2 := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change p.2 = r.2 at h₂
      rw [h₂] at h₁
      exact Prod.ext (add_right_cancel h₁) h₂
  have h₂ : (D.deviation y 0).h D.T.lab = 0 := by
    apply D.deviation_both y 1 0 (LinearMap.fst ℝ ℝ ℝ) _ hq
    · intro p r h
      simp only [hj,map_add,map_smul,hy,add_zero,smul_zero,show p.1 = r.1 from h]
    · intro f
      rw [Fin.sum_univ_three,add_comm (f 0)]
    · intro p r h
      simp only [hj,map_add,map_smul,addForm_apply,add_smul,show p.1 = r.1 from h,
        add_sub_add_right_eq_sub]
    · intro p r h
      have h₁ : p.1 + p.2 = r.1 + r.2 := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      change p.1 = r.1 at h₂
      rw [h₂] at h₁
      exact Prod.ext h₂ (add_left_cancel h₁)
  have hd : (D.deviation x 1 ⊓ D.deviation y 0).h D.T.lab = 0 :=
    le_antisymm ((Label.subadd _ _ _).trans (by rw [h₁,h₂,add_zero])) (Label.nonneg _ _)
  obtain ⟨i,ω,t,u,_,⟨ht,hu⟩,hn⟩ := Label.witness D.sum_positive hd
  let r := addForm (D.T.X i t) - addForm (D.T.X i u)
  have hr : r ≠ 0 := sub_ne_zero.mpr hn
  let v := D.b 2 i t - D.b 2 i u
  have h (j : Sensor) (z : M.X) (hz : (D.deviation z j).rel i ω t u) :
      M.F z - r⁻¹ • v ∈ M.privateImage j := by
    have hm : r⁻¹ • (r • M.F z - v) ∈ M.privateImage j :=
      (M.privateImage j).smul_mem _ (D.deviation_change z j hz)
    rwa [smul_sub,inv_smul_smul₀ hr] at hm
  exact ⟨r⁻¹ • v,(M.privateImage 2).smul_mem _ ((M.privateImage 2).sub_mem
    (D.mem 2 _ _) (D.mem 2 _ _)),h 1 x ht,h 0 y hu⟩

theorem private_converse (hs : ∀ j, M.tight a {j}) : a ∈ M.program :=
  Model.private_program P.valid (P.directional hs) (P.matching hs) P.minimal.1

end Asymp.Setting
end ThreeSensors
