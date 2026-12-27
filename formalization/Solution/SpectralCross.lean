module

public import Solution.Pair
public import Solution.CrossBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-! The three possible crossings in the spectral family. Each is parametrized
by the entire real eigenspace of the maximizing rational eigenvalue. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Module
namespace ThreeSensors.Spectral
variable {m : ℕ} (μ : Measure (Vec m × Vec m)) {Γ : End ℝ (Vec m)}

theorem eigen_coords (Γ : End ℝ (Vec m)) (t : ℚ) :
    ∃ z : Coords (multiplicity Γ t) →ₗ[ℝ] Vec m, Function.Injective z ∧
      ∀ x, Γ (z x) = (t : ℝ) • z x := by
  let E := LinearMap.ker (Γ - (t : ℝ) • LinearMap.id)
  let e := coordEquiv E
  exact ⟨E.subtype.comp e.toLinearMap, Subtype.val_injective.comp e.injective,fun x =>
    sub_eq_zero.mp ((e x).property : Γ (e x) - (t : ℝ) • (e x).val = 0)⟩

theorem cross_neg (Γ : End ℝ (Vec m)) :
    Nonempty ((spectralModel μ Γ).Cross (multiplicity Γ (-1))) := by
  obtain ⟨z,hz,he⟩ := eigen_coords Γ (-1)
  let f := (sumReadings m).rangeRestrict
  refine ⟨f.comp (z.prod 0),f.comp ((0 : _ →ₗ[ℝ] Vec m).prod z),?_,?_,?_⟩
  · intro t
    change (z t + Γ 0) + (0 + Γ (z t)) = 0
    simp [he]
  · intro x y h
    change z x + Γ 0 = z y + Γ 0 at h
    exact hz (add_right_cancel h)
  · intro i
    fin_cases i
    · exact Or.inr (Or.inl (fun x => rfl))
    · exact Or.inl fun x => rfl
    · right; right; intro x
      change z x + 0 = 0 + z x
      simp

theorem cross_half (hg : Function.Bijective Γ) :
    Nonempty ((spectralModel μ Γ).Cross (multiplicity Γ (1/2))) := by
  obtain ⟨z,hz,he⟩ := eigen_coords Γ (1/2)
  let f := (sumReadings m).rangeRestrict
  refine ⟨f.comp ((0 : _ →ₗ[ℝ] Vec m).prod z),f.comp ((-z).prod z),?_,?_,?_⟩
  · intro t
    change (0 + Γ (z t)) + (-z t + Γ (z t)) = 0
    rw [he]
    push_cast
    module
  · intro x y h
    change 0 + Γ (z x) = 0 + Γ (z y) at h
    exact hz (hg.1 (add_left_cancel h))
  · intro i
    fin_cases i
    · exact Or.inl fun x => rfl
    · exact Or.inr (Or.inr (fun x => rfl))
    · right; left; intro x
      exact neg_add_cancel (z x)

theorem cross_two (Γ : End ℝ (Vec m)) :
    Nonempty ((spectralModel μ Γ).Cross (multiplicity Γ 2)) := by
  obtain ⟨z,hz,he⟩ := eigen_coords Γ 2
  let f := (sumReadings m).rangeRestrict
  refine ⟨f.comp (z.prod 0),f.comp (z.prod (-z)),?_,?_,?_⟩
  · intro t
    change (z t + Γ 0) + (z t + Γ (-z t)) = 0
    rw [map_zero,map_neg,he]
    push_cast
    module
  · intro x y h
    change z x + Γ 0 = z y + Γ 0 at h
    exact hz (add_right_cancel h)
  · intro i
    fin_cases i
    · exact Or.inr (Or.inr (fun x => rfl))
    · exact Or.inl fun x => rfl
    · right; left; intro x
      exact add_neg_cancel (z x)

theorem cross (hg : Function.Bijective Γ) (hs : SpecialMax Γ) :
    Nonempty ((spectralModel μ Γ).Cross (maxMultiplicity Γ)) := by
  obtain ⟨t,ht,he⟩ := hs
  rw [← he]
  rcases ht with rfl|rfl|ht
  · exact cross_neg μ Γ
  · exact cross_half μ hg
  · rw [Set.mem_singleton_iff.mp ht]
    exact cross_two μ Γ
end ThreeSensors.Spectral
