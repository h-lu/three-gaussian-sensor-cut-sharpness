module

public import Solution.Pencil
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! Generic rank and maximal-rank perturbations over the rationals.
The exceptional scalars lie in a finite spectrum. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
namespace ThreeSensors.Blowup
variable {E F : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
  [AddCommGroup F] [Module ℚ F] (A B : E →ₗ[ℚ] F)

theorem generic_injective (hA : Function.Injective A) :
    ∀ᶠ c : ℚ in cofinite, Function.Injective (c • A + B) := by
  obtain ⟨p,hp⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  let T : Module.End ℚ E := -(p.comp B)
  have ht : ∀ᶠ c : ℚ in cofinite, ¬T.HasEigenvalue c :=
    eventually_cofinite.mpr (by simpa using T.finite_hasEigenvalue)
  filter_upwards [ht] with c hc
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro x hx
  change x = 0
  by_contra hn
  have hx' := congrArg p (LinearMap.mem_ker.mp hx)
  have he : p (A x) = x := DFunLike.congr_fun hp x
  rw [LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,he,map_zero] at hx'
  exact hc (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
    (eq_neg_of_add_eq_zero_left hx').symm,hn⟩)

theorem generic_injective_right (hB : Function.Injective B) :
    ∀ᶠ c : ℚ in cofinite, Function.Injective (c • A + B) := by
  have ht := (inv_injective (G := ℚ)).tendsto_cofinite.eventually (generic_injective B A hB)
  filter_upwards [ht,show ∀ᶠ c : ℚ in cofinite, c ≠ 0 from
    eventually_cofinite.mpr (by simp)] with c hi hc
  intro x y he
  have hx (z : E) : (c⁻¹ • B + A) z = c⁻¹ • ((c • A + B) z) := by
    simp only [LinearMap.add_apply,LinearMap.smul_apply,smul_add,inv_smul_smul₀ hc,add_comm]
  exact hi (by rw [hx,he,← hx])

theorem generic_rank :
    ∀ᶠ c : ℚ in cofinite, finrank ℚ A.range ≤ finrank ℚ (c • A + B).range := by
  obtain ⟨r,hr⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have he : A.comp r = A.range.subtype :=
    LinearMap.ext fun y => congrArg Subtype.val (DFunLike.congr_fun hr y)
  have hi : Function.Injective (A.comp r) := he.symm ▸ A.range.injective_subtype
  filter_upwards [generic_injective (A.comp r) (B.comp r) hi] with c hc
  have hj : Function.Injective ((c • A + B).comp r) := hc
  exact ((LinearMap.finrank_range_of_inj hj).symm.le).trans
    (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _))

theorem maximal_image (hm : ∀ c : ℚ, finrank ℚ (c • A + B).range ≤ finrank ℚ A.range)
    {x : E} (hx : A x = 0) : B x ∈ A.range := by
  let V := Submodule.span ℚ {B x}
  let g := V.mkQ
  obtain ⟨c,hc⟩ := (generic_rank (g.comp A) (g.comp B)).exists
  let T := c • A + B
  have hv : V ≤ T.range := by
    apply Submodule.span_le.mpr ∘ Set.singleton_subset_iff.mpr
    exact ⟨x,by simp [T,hx]⟩
  have he : c • g.comp A + g.comp B = g.comp T := by
    apply LinearMap.ext
    intro y
    simp [T]
  rw [he,LinearMap.range_comp,LinearMap.range_comp] at hc
  have hh := rank_on g T.range
  have hi := rank_on g A.range
  have hk : g.ker = V := V.ker_mkQ
  rw [hk,inf_eq_right.mpr hv] at hh
  rw [hk] at hi
  have hle : V ≤ A.range := by
    have hd : finrank ℚ V ≤ finrank ℚ (A.range ⊓ V : Submodule ℚ F) := by
      have hu : finrank ℚ T.range ≤ finrank ℚ A.range := hm c
      omega
    exact (Submodule.eq_of_le_of_finrank_le inf_le_right hd).ge.trans inf_le_left
  exact hle (Submodule.subset_span (Set.mem_singleton _))

end ThreeSensors.Blowup
