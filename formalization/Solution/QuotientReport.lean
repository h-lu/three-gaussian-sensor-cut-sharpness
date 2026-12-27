module

public import Solution.Array

/-! A local quotient report uses just the dimension of the remaining image. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

theorem quotient_report {E F G : Type}
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G] [FiniteDimensional ℚ G]
    (A : E →ₗ[ℚ] F) (T : G →ₗ[ℚ] F) (L : Submodule ℚ G) (hi : Function.Injective T)
    (hL : L.map T ≤ A.range) :
    ∃ (s : ℕ) (e : E →ₗ[ℚ] (Fin s → ℚ)),
      s + finrank ℚ L = finrank ℚ A.range ∧
      ∀ x, e x = 0 → A x ∈ T.range := by
  let W := L.map T
  let f := W.mkQ.comp A
  let s := finrank ℚ f.range
  let b := (finBasis ℚ f.range).equivFun
  refine ⟨s,b.toLinearMap.comp f.rangeRestrict,?_,fun x hx => ?_⟩
  · have he := rank_on W.mkQ A.range
    rw [W.ker_mkQ,inf_eq_right.mpr hL,rank_on_injective hi,← LinearMap.range_comp] at he
    exact he
  · have he : f.rangeRestrict x = 0 := b.injective (hx.trans (map_zero b).symm)
    have hw : A x ∈ W := (Submodule.Quotient.mk_eq_zero W).mp (congrArg Subtype.val he)
    obtain ⟨v,_,hv⟩ := hw
    exact ⟨v,hv⟩

end ThreeSensors.FieldCode
