module

public import Solution.SpectralWeights
import Mathlib.Tactic.FinCases

/-! The budget set and the entire continuum of minimal points of the spectral cuts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Module
namespace ThreeSensors.Spectral

variable {m : ℕ} (μ : Measure (Vec m × Vec m)) {Γ : End ℝ (Vec m)}
local notation "N" => spectralModel μ Γ
variable (hg : Function.Bijective Γ)
  (hi : Function.Bijective (Γ - (LinearMap.id : End ℝ (Vec m))))
  {a : Triple} {u : ℝ}

include hg hi in
theorem cuts_iff : a ∈ (N).cuts ↔ 0 ≤ a ∧
    ∀ i j, i ≠ j → (m : ℝ) ≤ a i + a j := by
  constructor
  · intro h
    constructor
    · intro i
      have he := h {i}
      rwa [cut_single,Nat.cast_zero,Finset.sum_singleton] at he
    · intro i j hij
      have he := h {i,j}
      rw [cut_many μ hg hi (by simp [hij]),Finset.sum_pair hij] at he
      exact he
  · rintro ⟨hn,h⟩ S
    rw [cutRank μ hg hi]
    split
    · obtain ⟨i,hei,j,hej,hij⟩ := Finset.one_lt_card.mp (show 1 < S.card from ‹_›)
      have hh := h i j hij
      rw [← Finset.sum_pair (f := a) hij] at hh
      exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.insert_subset hei (Finset.singleton_subset_iff.mpr hej)) (fun k _ _ => hn k))
    · rw [Nat.cast_zero]
      exact Finset.sum_nonneg fun i _ => hn i

include hg hi in
theorem cuts_three : a ∈ (N).cuts ↔ 0 ≤ a ∧
    (m : ℝ) ≤ a 0 + a 1 ∧ (m : ℝ) ≤ a 0 + a 2 ∧ (m : ℝ) ≤ a 1 + a 2 := by
  rw [cuts_iff μ hg hi]
  refine and_congr_right' ⟨fun h => ⟨h 0 1 (by decide),h 0 2 (by decide),h 1 2 (by decide)⟩,?_⟩
  rintro ⟨h₁,h₂,h₃⟩ i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact (hij rfl).elim | assumption | rwa [add_comm]

theorem deficit_iff {s : ℝ} :
    2*s + ∑ i, deficit m a s i ≤ (m : ℝ) ↔
      2*s ≤ (m : ℝ) ∧ s ≤ a 0 ∧ s ≤ a 1 ∧ s ≤ a 2 ∧
        (m : ℝ) ≤ a 0 + a 1 ∧ (m : ℝ) ≤ a 0 + a 2 ∧ (m : ℝ) ≤ a 1 + a 2 ∧
        2 * (m : ℝ) - (a 0 + a 1 + a 2) ≤ s := by
  simp only [Fin.sum_univ_three,deficit,add_max,max_add,max_le_iff]
  constructor <;> intro h <;> repeat' apply And.intro
  all_goals linarith

include hg hi in
theorem program_iff : a ∈ (N).program ↔ a ∈ (N).cuts ∧
    (m : ℝ) + maxMultiplicity Γ ≤ ∑ i, a i := by
  rw [scalar_test μ hg hi,cuts_three μ hg hi,Fin.sum_univ_three]
  constructor
  · rintro ⟨ha,s,_,hs,he⟩
    obtain ⟨_,_,_,_,h₁,h₂,h₃,h₄⟩ := deficit_iff.mp he
    exact ⟨⟨ha,h₁,h₂,h₃⟩,by linarith⟩
  · rintro ⟨⟨ha,h₁,h₂,h₃⟩,h⟩
    have hd : (maxMultiplicity Γ : ℝ) ≤ m := by exact_mod_cast maxMultiplicity_le Γ
    let s := max (2 * (m : ℝ) - (a 0 + a 1 + a 2)) 0
    refine ⟨ha,s,le_max_right _ _,max_le (by linarith) (by linarith),deficit_iff.mpr
      ⟨?_,max_le (by linarith) (ha 0),max_le (by linarith) (ha 1),max_le (by linarith)
        (ha 2),h₁,h₂,h₃,le_max_left _ _⟩⟩
    have hs : s ≤ (m : ℝ) / 2 := max_le (by linarith) (by positivity)
    linarith

include hg hi in
theorem program : (N).program =
    {a ∈ (N).cuts | (m : ℝ) + maxMultiplicity Γ ≤ ∑ i, a i} :=
  Set.ext fun _ => program_iff μ hg hi

theorem permuted_at (m : ℕ) (u : ℝ) (π : Equiv.Perm Sensor) (i : Sensor) :
    permutedBudget m u π i = if i = π.symm 0 then u else m - u := by
  simp [permutedBudget,Equiv.eq_symm_apply]

theorem sum_permuted (m : ℕ) (u : ℝ) (π : Equiv.Perm Sensor) :
    ∑ i, permutedBudget m u π i = 2 * (m : ℝ) - u := by
  rw [← π.symm.sum_comp,Fin.sum_univ_three]
  simp [permutedBudget]
  ring

include hg hi in
theorem permuted_minimal (hu : u ∈ Set.Icc (0 : ℝ) (halfDimension m))
    (π : Equiv.Perm Sensor) : permutedBudget m u π ∈ (N).minimal := by
  obtain ⟨hu,hu'⟩ := hu
  unfold halfDimension at hu'
  constructor
  · rw [cuts_iff μ hg hi]
    constructor
    · intro i
      change (0 : ℝ) ≤ permutedBudget m u π i
      rw [permuted_at]
      split <;> linarith
    · intro i j hij
      rw [permuted_at,permuted_at]
      split_ifs with h k k
      · exact (hij (h.trans k.symm)).elim
      all_goals linarith
  · intro b hb hle
    have hp := ((cuts_iff μ hg hi).mp hb).2
    let k := π.symm 0
    have hk : b k ≤ u := by simpa [k,permutedBudget] using hle k
    have he (i : Sensor) (hi : i ≠ k) : b i = (m : ℝ) - u ∧ b k = u := by
      have hi' := hle i
      rw [permuted_at,ite_eq_right hi] at hi'
      constructor <;> linarith [hp i k hi]
    have he' : b k = u :=
      (he (π.symm 1) (π.symm.injective.ne (by decide))).2
    funext i
    rw [permuted_at]
    split
    · exact (congrArg b ‹_›).trans he'
    · exact (he i ‹_›).1

include hg hi in
theorem below_cut (ha : a ∈ (N).cuts) :
    ∃ u ∈ Set.Icc (0 : ℝ) (halfDimension m), ∃ π : Equiv.Perm Sensor,
      permutedBudget m u π ≤ a := by
  obtain ⟨k,_,hk⟩ := Finset.univ.exists_min_image a Finset.univ_nonempty
  obtain ⟨hn,hp⟩ := (cuts_iff μ hg hi).mp ha
  let u := min (a k) (halfDimension m)
  let π := Equiv.swap k (0 : Sensor)
  have he : π.symm 0 = k := Equiv.swap_apply_right k 0
  refine ⟨u,⟨le_min (hn k) (by unfold halfDimension; positivity),min_le_right _ _⟩,π,fun i => ?_⟩
  rw [permuted_at,he]
  split
  · subst i
    exact min_le_left _ _
  · have hl := hp i k ‹_›
    have hl' := hk i (Finset.mem_univ _)
    unfold u halfDimension
    rw [min_def]
    split <;> linarith

include hg hi in
theorem minimal : (N).minimal = {a | ∃ u ∈ Set.Icc (0 : ℝ) (halfDimension m),
    ∃ π : Equiv.Perm Sensor, a = permutedBudget m u π} := by
  ext a
  constructor
  · intro ha
    obtain ⟨u,hu,π,hπ⟩ := below_cut μ hg hi ha.1
    exact ⟨u,hu,π,(ha.2 _ (permuted_minimal μ hg hi hu π).1 hπ).symm⟩
  · rintro ⟨u,hu,π,rfl⟩
    exact permuted_minimal μ hg hi hu π

end ThreeSensors.Spectral
