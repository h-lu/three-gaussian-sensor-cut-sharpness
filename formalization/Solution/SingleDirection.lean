module

public import Solution.EntropyWitness
public import Solution.NoiseEntropy

/-! Test along any single direction of the support. Only sensors on
which that direction is nonzero may contribute to its target. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Asymp
variable {M : Model} {a : Triple}

namespace PrivateData
variable {s : World} {E : Type} [AddCommGroup E] [Module ℝ E]
  {J : E →ₗ[ℝ] M.X} (D : PrivateData s J)

theorem recover_from {j : Sensor} {A : Label D.T.sample}
    (h : A ≤ D.T.obs ((M.reading j).comp J)) :
    (Label.ker (D.b j)).h (A ⊓ D.T.lab) = 0 :=
  le_antisymm ((Label.h_mono _ (inf_le_inf_right _ h)).trans_eq (D.recover j)) (Label.nonneg _ _)

theorem zero_reading (j : Sensor) (h : ∀ x, M.reading j (J x) = 0) :
    (Label.ker (D.b j)).h D.T.lab = 0 := by
  have he := D.recover_from (j := j) (A := ⊤)
    (fun i _ t u _ => (h (D.T.X i t)).trans (h (D.T.X i u)).symm)
  rwa [top_inf_eq] at he

end PrivateData

namespace Setting
variable (P : Setting M a)
include P

theorem directional (hs : ∀ j, M.tight a {j}) : M.Directional := by
  classical
  intro x
  let J := LinearMap.toSpanSingleton ℝ M.X x
  obtain ⟨D⟩ := P.private_data hs J
  let S := Finset.univ.filter fun j => M.reading j x = 0
  have hh : (Label.bundle (fun j => Label.ker (D.b j)) S).h D.T.lab = 0 := by
    apply Label.bundle_zero
    intro j hj
    apply D.zero_reading
    intro v
    rw [show J v = v • x from rfl,map_smul,(Finset.mem_filter.mp hj).2,smul_zero]
  obtain ⟨i,ω,t,u,h,he,hn⟩ := Label.witness (D.T.full_scalar D.full) hh
  have htu : D.T.X i t ≠ D.T.X i u := hn
  let d := D.T.X i t - D.T.X i u
  have hd : d ≠ 0 := sub_ne_zero.mpr htu
  refine ⟨fun j => d⁻¹ • (D.b j i t - D.b j i u),
    fun j => (M.privateImage j).smul_mem _ ((M.privateImage j).sub_mem
      (D.mem j i t) (D.mem j i u)),?_,?_⟩
  · intro j hj
    have he' : D.b j i t = D.b j i u :=
      (Label.bundle_rel (fun j => Label.ker (D.b j)) S i ω t u).mp he j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    simp only [he',sub_self,smul_zero]
  · have hh := sub_eq_sub_iff_sub_eq_sub.mp (D.residual i ω t u h)
    change M.F (D.T.X i t • x) - M.F (D.T.X i u • x) = _ at hh
    rw [map_smul,map_smul,← sub_smul] at hh
    rw [← Finset.smul_sum,Finset.sum_sub_distrib,← hh]
    exact inv_smul_smul₀ hd _

end Setting
end ThreeSensors.Asymp
