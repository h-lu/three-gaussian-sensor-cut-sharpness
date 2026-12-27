module

public import Solution.FieldError

/-! Finite residues and divisibility of differences, including negative
integer values represented in the rationals. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable {m : ℕ}

def residue (hm : 0 < m) (q : ℚ) : Fin m :=
  ⟨(⌊q⌋ % (m : ℤ)).toNat,by
    have hn : (m : ℤ) ≠ 0 := by positivity
    rw [Int.toNat_lt (Int.emod_nonneg _ hn)]
    simpa using Int.emod_lt ⌊q⌋ hn⟩

theorem residue_sub {x y : ℚ} (hx : Whole x) (hy : Whole y) {hm : 0 < m}
    (he : residue hm x = residue hm y) :
    ∃ z : ℚ, Whole z ∧ x-y = m*z := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have hn : (m : ℤ) ≠ 0 := by positivity
  have hh : a % (m : ℤ) = b % (m : ℤ) := by
    simpa [residue,Int.toNat_of_nonneg (Int.emod_nonneg _ hn)]
      using congrArg (fun i : Fin m => (i.val : ℤ)) he
  obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh)
  exact ⟨z,⟨z,rfl⟩,by exact_mod_cast hz⟩

variable {K : FieldOfData} [FiniteDimensional ℚ K]

theorem raw_residue {x y : K} (hx : Integral K x) (hy : Integral K y) {hm : 0 < m}
    (he : ∀ i, residue hm (dual K x i) = residue hm (dual K y i)) :
    ∃ z : K, Integral K z ∧ x-y = (m : ℚ) • z := by
  choose w hw he' using fun i => residue_sub (hx i) (hy i) (he i)
  refine ⟨(dual K).symm w,?_,?_⟩
  · unfold Integral
    rw [LinearEquiv.apply_symm_apply]
    exact hw
  · apply (dual K).injective
    rw [map_sub,map_smul,LinearEquiv.apply_symm_apply]
    exact funext he'

end ThreeSensors.FieldCode
