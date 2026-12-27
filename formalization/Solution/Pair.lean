module

public import Solution.Graph
public import Solution.Support
public import Solution.Translate
import Mathlib.Tactic.FinCases

/-! The embedding, centering and rational geometric multiplicities of Corollary 3.1. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Module
namespace ThreeSensors

variable {m : ℕ} (Γ : End ℝ (Vec m))

theorem multiplicity_le_dim (t : ℚ) : multiplicity Γ t ≤ m :=
  Submodule.finrank_le _ |>.trans_eq (finrank_vec _)

theorem multiplicities_bounded : BddAbove (Set.range (multiplicity Γ)) :=
  ⟨m, by rintro _ ⟨t,rfl⟩; exact multiplicity_le_dim Γ t⟩

theorem multiplicity_le_max (t : ℚ) : multiplicity Γ t ≤ maxMultiplicity Γ :=
  le_csSup (multiplicities_bounded Γ) ⟨t,rfl⟩

theorem exists_maxMultiplicity : ∃ t, multiplicity Γ t = maxMultiplicity Γ :=
  Nat.sSup_mem (Set.range_nonempty _) (multiplicities_bounded Γ)

theorem maxMultiplicity_le : maxMultiplicity Γ ≤ m :=
  csSup_le (Set.range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact multiplicity_le_dim Γ t)

theorem spectralMaximum : Plan.spectralMaximum := by
  intro m Γ
  obtain ⟨t,ht⟩ := exists_maxMultiplicity Γ
  refine ⟨maxMultiplicity_le Γ,⟨t,ht⟩,?_,?_⟩
  · intro h r
    exact Submodule.finrank_eq_zero.mp
      (Nat.eq_zero_of_le_zero ((multiplicity_le_max Γ r).trans_eq h))
  · intro h
    rw [← ht]
    exact Submodule.finrank_eq_zero.mpr (h t)

theorem specialMax_of_zero (h : maxMultiplicity Γ = 0) : SpecialMax Γ :=
  ⟨-1,by simp,le_antisymm (multiplicity_le_max Γ _)
    (h.trans_le (Nat.zero_le _))⟩

variable (μ : Measure (Vec m × Vec m))

@[simp] theorem sumReadings_zero (z : Vec m × Vec m) : sumReadings m z 0 = z.1 := rfl
@[simp] theorem sumReadings_one (z : Vec m × Vec m) : sumReadings m z 1 = z.2 := rfl
@[simp] theorem sumReadings_two (z : Vec m × Vec m) : sumReadings m z 2 = z.1 + z.2 := rfl

theorem sumReadings_apply (x y : Vec m) : sumReadings m (x,y) = ![x,y,x+y] := by
  funext i
  fin_cases i <;> rfl

theorem sumReadings_injective (m : ℕ) : Function.Injective (sumReadings m) :=
  fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)

theorem spectral_F (z : Vec m × Vec m) :
    (spectralModel μ Γ).F ((sumReadings m).rangeRestrict z) = z.1 + Γ z.2 := rfl

theorem spectral_F_surjective : Function.Surjective (spectralModel μ Γ).F := by
  intro v
  change Vec m at v
  exact ⟨(sumReadings m).rangeRestrict (v,0), by change v + Γ 0 = v; simp⟩

theorem spectral_reading_surjective (i : Sensor) :
    Function.Surjective ((spectralModel μ Γ).reading i) := by
  intro v
  change Vec m at v
  fin_cases i
  · exact ⟨(sumReadings m).rangeRestrict (v,0),rfl⟩
  · exact ⟨(sumReadings m).rangeRestrict (0,v),rfl⟩
  · exact ⟨(sumReadings m).rangeRestrict (v,0),add_zero v⟩

theorem spectral_valid (hg : IsGaussian μ) (hs : μ.support = Set.univ)
    (hc : (∫ x, x ∂μ) = 0) : (spectralModel μ Γ).Valid := by
  let f := (sumReadings m).rangeRestrict
  have hg' := gaussian_linear (μ := μ) f
  refine ⟨hg',?_,IsGaussian.integrable_id (μ := μ.map f),gaussian_linear_centered hc f,
    spectral_reading_surjective Γ μ,spectral_F_surjective Γ μ⟩
  change (μ.map f).support = Set.univ
  exact support_map_surjective f.continuous_of_finiteDimensional
    f.continuous_of_finiteDimensional.measurable
    (LinearMap.range_eq_top.mp (sumReadings m).range_rangeRestrict) hs

theorem pairIdentification : Plan.pairIdentification :=
  fun _ μ Γ => ⟨fun x y => ⟨sumReadings_apply x y,spectral_F Γ μ (x,y)⟩,
    spectral_valid Γ μ⟩

theorem centerPair : Plan.centerPair := by
  intro n μ Γ hg hs
  let a := ∫ z, z ∂μ
  let f := (sumReadings n).rangeRestrict
  let ν := (μ.map fun z => z - a).map f
  obtain ⟨hg',hs',hc'⟩ := center_gaussian hs
  refine ⟨spectral_valid Γ _ hg' hs' hc',?_⟩
  apply (spectralModel μ Γ).translates_both (f (-a)) ν
  change (μ.map fun z => z - a).map f = (μ.map f).map (fun z => z + f (-a))
  have hm := f.continuous_of_finiteDimensional.measurable
  rw [Measure.map_map hm (by fun_prop), Measure.map_map (by fun_prop) hm]
  simp [Function.comp_def,sub_eq_add_neg]

end ThreeSensors
