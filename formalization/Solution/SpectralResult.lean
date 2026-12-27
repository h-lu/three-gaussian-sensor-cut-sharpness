module

public import Solution.Operational
public import Solution.SpectralCharts

/-! Operational necessity on the entire spectral minimal set, the unit-price
gap and the full statement for a Gaussian pair of arbitrary mean. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Module
open scoped ENNReal
namespace ThreeSensors.Spectral
variable {m : ℕ} {μ : Measure (Vec m × Vec m)} {Γ : End ℝ (Vec m)}
local notation "N" => spectralModel μ Γ
variable (hg : Function.Bijective Γ)
  (hi : Function.Bijective (Γ - (LinearMap.id : End ℝ (Vec m))))
  {u : ℝ} (hμ : IsGaussian μ) (hs : μ.support = Set.univ)

include hg hi in
theorem centered_small (h : (N).Valid) (π : Equiv.Perm Sensor)
    (ha : permutedBudget m u π ∈ (N).sequential (N).MSE) :
    u ≤ (m : ℝ) - maxMultiplicity Γ := by
  obtain ⟨t,ht⟩ := exists_maxMultiplicity Γ
  obtain ⟨l,hl,e,he⟩ := eigen_split Γ t
  obtain ⟨o,r,hk,⟨C⟩⟩ := charts μ hg hi e he (π.symm 0)
  have hm : (multiplicity Γ t : ℝ) + l = m := by exact_mod_cast hl
  have hk' : permutedBudget m u π o.k = u := by rw [permuted_at,ite_eq_left hk]
  have hu (i : Sensor) (hi : i ≠ o.k) :
      permutedBudget m u π i = (multiplicity Γ t : ℝ) + l - permutedBudget m u π o.k := by
    rw [hm,hk',permuted_at,← hk,ite_eq_right hi]
  have hle := C.small h ha (hu _ o.ik) (hu _ o.jk)
  rw [hk'] at hle
  rw [← ht]
  linarith

include hg hi hμ hs in
theorem attainable (hu : u ∈ Set.Icc (0 : ℝ) (halfDimension m)) (π : Equiv.Perm Sensor) :
    (permutedBudget m u π ∈ (N).full (N).MSE ↔ u ≤ (m : ℝ) - maxMultiplicity Γ) ∧
    (permutedBudget m u π ∈ (N).sequential (N).MSE ↔ u ≤ (m : ℝ) - maxMultiplicity Γ) := by
  have hl : permutedBudget m u π ∈ (N).sequential (N).MSE → u ≤ (m : ℝ) - maxMultiplicity Γ := by
    obtain ⟨h,h₁,h₂⟩ := centerPair m μ Γ hμ hs
    rw [(h₁.regions h₂).2.1]
    exact centered_small hg hi h π
  have hr : u ≤ (m : ℝ) - maxMultiplicity Γ → permutedBudget m u π ∈ (N).full (N).MSE :=
    fun he => mse hμ hs Γ ((permuted_program μ hg hi hu π).mpr he)
  exact ⟨⟨fun ha => hl ((N).full_subset_sequential _ ha),hr⟩,
    ⟨hl,fun he => (N).full_subset_sequential _ (hr he)⟩⟩

include hg hi hμ hs in
theorem sharp_iff :
    (N).full (N).MSE = (N).cuts ↔ 2 * maxMultiplicity Γ ≤ m := by
  refine ⟨fun h => ?_,full_of_dim hg hi hμ hs⟩
  have hu : halfDimension m ∈ Set.Icc 0 (halfDimension m) :=
    ⟨by unfold halfDimension; positivity,le_rfl⟩
  have he := (attainable hg hi hμ hs hu (Equiv.refl _)).1.mp
    (h.symm ▸ half_in_cuts μ hg hi)
  unfold halfDimension at he
  exact_mod_cast (show 2 * (maxMultiplicity Γ : ℝ) ≤ m from by linarith)

include hg hi hμ hs in
theorem sum_gap (hd : m < 2 * maxMultiplicity Γ) :
    ENNReal.ofReal (sumBenchmark m) < (N).lowerCost (fun _ => 1) := by
  let ν := μ.map (fun x => x - (∫ z, z ∂μ))
  obtain ⟨h,h₁,h₂⟩ := centerPair m μ Γ hμ hs
  rw [h₁.lowerCost_eq h₂,← unit_min ν hg hi]
  have hp : ∀ i : Sensor, 0 < (fun _ : Sensor => (1:ℝ)) i := fun _ => zero_lt_one
  refine (h.cutMinimum_le_lowerCost (p := fun _ => 1) (fun i => (hp i).le)).lt_of_ne ?_
  intro he
  obtain ⟨a,ha,hs',hm⟩ := h.positive_face hp he.symm
  change a ∈ (spectralModel ν Γ).minimal at hm
  rw [minimal ν hg hi] at hm
  obtain ⟨u,hu,π,rfl⟩ := hm
  have hl := centered_small hg hi h π hs'
  exact unit_disjoint ν hg hi hd ⟨_,ha,(permuted_program ν hg hi hu π).mpr hl⟩

theorem result : corollary_3_1_goal := by
  intro m μ Γ hμ hs hg hi
  exact ⟨cutRank μ hg hi,program μ hg hi,minimal μ hg hi,
    fun _ hu => attainable hg hi hμ hs hu,sharp_iff hg hi hμ hs,sum_gap hg hi hμ hs,
    special_mse_eq hg hi hμ hs,special_ae_eq hg hi hμ hs⟩

end ThreeSensors.Spectral
