module

public import Solution.SpectralEquations

/-! Every rational direction, including the vertical direction, in the spectral example. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Module
namespace ThreeSensors.Spectral
variable {m : ℕ} (μ : Measure (Vec m × Vec m)) (Γ : End ℝ (Vec m))
local notation "N" => spectralModel μ Γ

theorem star_coordinates (p : (N).stars) :
    proj μ Γ p.val.1 = -Γ (proj μ Γ p.val.2) := by
  obtain ⟨hp,hq,hs⟩ := p.property
  rw [mem_U,matrix_zero] at hp
  rw [mem_U,matrix_one] at hq
  rw [mem_U,matrix_two,map_add,Prod.snd_add,hp,hq] at hs
  exact eq_neg_of_add_eq_zero_left hs

theorem star_exists (y : Vec m) : ∃ p : (N).stars, proj μ Γ p.val.2 = y := by
  let e := equiv μ Γ
  let u := e.symm (-Γ y,-Γ y)
  let v := e.symm (y,Γ y)
  have hu : equiv μ Γ u = (-Γ y,-Γ y) := e.apply_symm_apply _
  have hv : equiv μ Γ v = (y,Γ y) := e.apply_symm_apply _
  have h : (u,v) ∈ (N).stars := by
    refine ⟨?_,?_,?_⟩
    · change u ∈ (N).U 0
      rw [mem_U,matrix_zero,proj_apply,hu]
    · change v ∈ (N).U 1
      rw [mem_U,matrix_one,proj_apply,hv]
    · change u+v ∈ (N).U 2
      rw [mem_U,matrix_two,map_add,hu,hv]
      exact neg_add_cancel _
  exact ⟨⟨(u,v),h⟩,congrArg Prod.fst hv⟩

theorem mixed_slope (t : ℚ) :
    ((N).mixed (slope t)).map (proj μ Γ) =
      LinearMap.range (Γ - (t : ℝ) • LinearMap.id) := by
  rw [slope,Model.mixed_line,← LinearMap.range_comp]
  have he (p : (N).stars) :
      ((proj μ Γ).comp ((N).pencil (1,t))) p =
        -(Γ (proj μ Γ p.val.2) - (t : ℝ) • proj μ Γ p.val.2) := by
    rw [LinearMap.comp_apply,Model.pencil_apply,map_add,map_smul,map_smul,
      star_coordinates μ Γ p]
    simp [sub_eq_add_neg,add_comm]
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨-proj μ Γ p.val.2,by rw [he,map_neg]; rfl⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨p,hp⟩ := star_exists μ Γ y
    exact ⟨-p,by rw [map_neg,he,hp,neg_neg]; rfl⟩

theorem mixed_vertical : ((N).mixed vertical).map (proj μ Γ) = ⊤ := by
  rw [vertical,Model.mixed_line,← LinearMap.range_comp]
  refine LinearMap.range_eq_top.mpr fun y => ?_
  obtain ⟨p,hp⟩ := star_exists μ Γ y
  exact ⟨p,by simp [Model.pencil_apply,hp]⟩

theorem quotientRank_le (J : Finset Block) (E : Plane) : (N).quotientRank J E ≤ m := by
  rw [Model.quotientRank_with _ (ker_proj μ Γ)]
  exact (Submodule.finrank_le _).trans_eq (finrank_vec _)

theorem rank_slope (t : ℚ) :
    (N).quotientRank ∅ (slope t) + multiplicity Γ t = m := by
  rw [Model.quotientRank_empty,rank_on_eq ((N).ker_D.trans (ker_proj μ Γ).symm),
    mixed_slope,multiplicity,LinearMap.finrank_range_add_finrank_ker,finrank_vec]

theorem rank_vertical : (N).quotientRank ∅ vertical = m := by
  rw [Model.quotientRank_empty,rank_on_eq ((N).ker_D.trans (ker_proj μ Γ).symm),
    mixed_vertical,finrank_top,finrank_vec]

theorem rank_plane (J : Finset Block) : (N).quotientRank J ⊤ = m :=
  le_antisymm (quotientRank_le μ Γ _ _)
    ((rank_vertical μ Γ).symm.trans_le ((N).quotientRank_mono (Finset.empty_subset _) le_top))

theorem rank_of_singleton {J : Finset Block} {i : Sensor} (h : Block.single i ∈ J) (E : Plane) :
    (N).quotientRank J E = m := by
  have he : (N).quotientRank {Block.single i} ⊥ = m := by
    rw [Model.quotientRank_one,Model.common_single,rank_D_U]
  exact le_antisymm (quotientRank_le μ Γ _ _)
    (he.symm.trans_le ((N).quotientRank_mono (Finset.singleton_subset_iff.mpr h) bot_le))

theorem rank_empty_min (E : Plane) {z : ℝ}
    (hd : z ≤ (m : ℝ) - maxMultiplicity Γ) (hp : 2*z ≤ (m : ℝ)) :
    (finrank ℚ E : ℝ) * z ≤ ((N).quotientRank ∅ E : ℝ) := by
  rcases plane_cases E with rfl | ⟨t,rfl⟩ | rfl | rfl
  · simp
  · rw [dim_slope,Nat.cast_one,one_mul]
    have h := rank_slope μ Γ t
    have h' := multiplicity_le_max Γ t
    exact hd.trans (sub_le_iff_le_add.mpr (by exact_mod_cast (show m ≤
      (N).quotientRank ∅ (slope t) + maxMultiplicity Γ by omega)))
  · rw [dim_vertical,Nat.cast_one,one_mul,rank_vertical]
    linarith
  · rw [dim_plane,rank_plane]
    exact_mod_cast hp

end ThreeSensors.Spectral
