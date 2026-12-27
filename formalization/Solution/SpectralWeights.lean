module

public import Solution.SpectralRanks
public import Solution.Program

/-! Reduction of all eight weights to the scalar test in Corollary 3.1. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Module

namespace ThreeSensors.Spectral
variable {m : ℕ} (μ : Measure (Vec m × Vec m)) {Γ : End ℝ (Vec m)}
local notation "N" => spectralModel μ Γ
variable (hg : Function.Bijective Γ)
  (hi : Function.Bijective (Γ - (LinearMap.id : End ℝ (Vec m))))
  {a u : Triple} {s : ℝ}

include hg hi in
theorem ordinary_singletons {z : Block → ℝ} (h : (N).Admissible z s) :
    z = singles (fun i => z (Block.single i)) := by
  apply eq_singles
  intro S hS
  have hr := h.rank {S} ⊥
  rw [Model.quotientRank_one,common_zero μ hg hi hS,Submodule.map_bot,finrank_bot,
    finrank_bot] at hr
  exact le_antisymm (by simpa using hr) (h.ordinary S)

theorem admissible_iff :
    (N).Admissible (singles u) s ↔
      0 ≤ u ∧ 0 ≤ s ∧ s ≤ (m : ℝ) - maxMultiplicity Γ ∧
        2*s + ∑ i, u i ≤ (m : ℝ) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := exists_maxMultiplicity Γ
    have he := rank_slope μ Γ t
    rw [ht] at he
    have hr := h.rank ∅ (slope t)
    have hp := h.rank Finset.univ ⊤
    rw [rank_plane,dim_plane,sum_singles] at hp
    rw [dim_slope,Nat.cast_one,one_mul,Finset.sum_empty,add_zero] at hr
    refine ⟨fun i => ?_,h.star,sub_le_iff_le_add.mp ?_,by exact_mod_cast hp⟩
    · simpa using h.ordinary (Block.single i)
    · have he' : ((N).quotientRank ∅ (slope t) : ℝ) + maxMultiplicity Γ = m := by
        exact_mod_cast he
      linarith
  · rintro ⟨hu,hs,hd,hp⟩
    refine ⟨singles_nonneg hu,hs,?_⟩
    intro J E
    by_cases hJ : ∃ i, Block.single i ∈ J
    · obtain ⟨i,hi⟩ := hJ
      rw [rank_of_singleton μ Γ hi]
      have hle : ∑ S ∈ J, singles u S ≤ ∑ S, singles u S :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun S _ _ => singles_nonneg hu S)
      rw [sum_singles] at hle
      exact (add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast plane_dim_le E)
        hs) hle).trans hp
    · have hzero : ∑ S ∈ J, singles u S = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        rcases Block.cases S with ⟨i,rfl⟩ | h
        · exact (hJ ⟨i,hS⟩).elim
        · exact singles_nonsingle u h
      rw [hzero,add_zero]
      have hle := (N).quotientRank_mono (E := E) (Finset.empty_subset J) le_rfl
      have hn : 0 ≤ ∑ i, u i := Finset.sum_nonneg fun i _ => hu i
      exact (rank_empty_min μ Γ E hd (by linarith)).trans (by exact_mod_cast hle)

def deficit (m : ℕ) (a : Triple) (s : ℝ) (i : Sensor) : ℝ := max ((m : ℝ) - a i - s) 0

include hg hi in
theorem scalar_test : a ∈ (N).program ↔ 0 ≤ a ∧
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ (m : ℝ) - maxMultiplicity Γ ∧
      2*s + ∑ i, deficit m a s i ≤ (m : ℝ) := by
  rw [Model.mem_program_iff]
  apply and_congr_right'
  constructor
  · rintro ⟨z,s,hz,hD⟩
    let u (i : Sensor) := z (Block.single i)
    have he : z = singles u := ordinary_singletons μ hg hi hz
    rw [he] at hz hD
    obtain ⟨hu,hs,hd,hp⟩ := (admissible_iff μ).mp hz
    refine ⟨s,hs,hd,le_trans (add_le_add_right (Finset.sum_le_sum ?_) _) hp⟩
    intro i _
    have h := hD i
    rw [dim_U,incident_singles] at h
    exact max_le (by linarith) (hu i)
  · rintro ⟨s,hs,hd,hp⟩
    have hn : 0 ≤ deficit m a s := fun _ => le_max_right _ _
    refine ⟨_,_,(admissible_iff μ).mpr ⟨hn,hs,hd,hp⟩,fun i => ?_⟩
    rw [dim_U,incident_singles]
    exact sub_le_iff_le_add'.mp (le_max_left _ _)

end ThreeSensors.Spectral
