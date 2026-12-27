module

public import Solution.SpectralRegion
public import Solution.SpectralCross
public import Solution.PriceLower

/-! The unit-price face and the crossing converses for general Gaussian means. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Module ProbabilityTheory
namespace ThreeSensors.Spectral
variable {m : ℕ} (μ : Measure (Vec m × Vec m)) {Γ : End ℝ (Vec m)}
local notation "N" => spectralModel μ Γ
variable (hg : Function.Bijective Γ)
  (hi : Function.Bijective (Γ - (LinearMap.id : End ℝ (Vec m))))
  {a : Triple} {u : ℝ}

theorem unit_cost (a : Triple) : cost (fun _ => 1) a = ∑ i, a i := by simp [cost]

include hg hi in
theorem sum_ge (ha : a ∈ (N).cuts) : sumBenchmark m ≤ ∑ i, a i := by
  obtain ⟨_,h₁,h₂,h₃⟩ := (cuts_three μ hg hi).mp ha
  rw [Fin.sum_univ_three]
  unfold sumBenchmark halfDimension
  linarith

include hg hi in
theorem half_in_cuts : permutedBudget m (halfDimension m) (Equiv.refl _) ∈ (N).cuts :=
  (permuted_minimal μ hg hi ⟨by unfold halfDimension; positivity,le_rfl⟩ _).1

include hg hi in
theorem unit_min : (N).cutMinimum (fun _ => 1) = sumBenchmark m := by
  have hm := (N).least_cutMinimum (p := fun _ => 1) (fun _ => zero_le_one)
  have hle := hm.2 ⟨_,half_in_cuts μ hg hi,rfl⟩
  rw [unit_cost,sum_permuted] at hle
  obtain ⟨a,ha,he⟩ := hm.1
  apply le_antisymm _ (le_trans (sum_ge μ hg hi ha) ((unit_cost a).symm.trans he).le)
  unfold sumBenchmark halfDimension at *
  linarith

include hg hi in
theorem permuted_program (hu : u ∈ Set.Icc (0 : ℝ) (halfDimension m)) (π : Equiv.Perm Sensor) :
    permutedBudget m u π ∈ (N).program ↔ u ≤ (m : ℝ) - maxMultiplicity Γ := by
  rw [program_iff μ hg hi,and_iff_right (permuted_minimal μ hg hi hu π).1,sum_permuted]
  constructor <;> intro h <;> linarith

include hg hi in
theorem cuts_subset_program :
    (N).cuts ⊆ (N).program ↔ 2 * maxMultiplicity Γ ≤ m := by
  constructor
  · intro hs
    have h := (program_iff μ hg hi).mp (hs (half_in_cuts μ hg hi)) |>.2
    rw [sum_permuted] at h
    unfold halfDimension at h
    exact_mod_cast (show 2 * (maxMultiplicity Γ : ℝ) ≤ m by linarith)
  · intro hd a ha
    have hd' : 2 * (maxMultiplicity Γ : ℝ) ≤ m := by exact_mod_cast hd
    have h := sum_ge μ hg hi ha
    unfold sumBenchmark halfDimension at h
    exact (program_iff μ hg hi).mpr ⟨ha,by linarith⟩

include hg hi in
theorem unit_disjoint (hd : m < 2 * maxMultiplicity Γ) :
    ¬ ((N).face (fun _ => 1) ∩ (N).program).Nonempty := by
  rintro ⟨a,⟨_,he⟩,ha⟩
  rw [unit_cost,unit_min μ hg hi] at he
  unfold sumBenchmark halfDimension at he
  have hd' : (m:ℝ) < 2 * (maxMultiplicity Γ : ℝ) := by exact_mod_cast hd
  linarith [((program_iff μ hg hi).mp ha).2]

variable (hμ : IsGaussian μ) (hs : μ.support = Set.univ)
include hg hi hμ hs in
theorem special_mse (hx : SpecialMax Γ) (hd : maxMultiplicity Γ ≤ 2) :
    (N).sequential (N).MSE ⊆ (N).program := by
  let ν := μ.map fun x => x - (∫ y, y ∂μ)
  obtain ⟨h,h₁,h₂⟩ := centerPair m μ Γ hμ hs
  rw [(h₁.regions h₂).2.1]
  obtain ⟨X⟩ := cross ν hg hx
  intro a ha
  exact (program_iff μ hg hi).mpr ⟨h.sequential_subset_cuts ha,X.mse h hd ha⟩

include hg hi hμ hs in
theorem special_ae (hx : SpecialMax Γ) :
    (N).sequential (N).AlmostSure ⊆ (N).program := by
  let ν := μ.map fun x => x - (∫ y, y ∂μ)
  obtain ⟨h,h₁,h₂⟩ := centerPair m μ Γ hμ hs
  let := h.prob
  rw [(h₁.regions h₂).2.2.2.1]
  obtain ⟨X⟩ := cross ν hg hx
  intro a ha
  exact (program_iff μ hg hi).mpr ⟨h.sequential_subset_cuts
    ((spectralModel ν Γ).sequential_ae_subset_mse ha),X.almostSure h ha⟩

end ThreeSensors.Spectral
