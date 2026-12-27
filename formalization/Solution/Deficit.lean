module

public import Solution.JointNoise

/-! A single choice of the three deficits gives all subset bounds
simultaneously. The singleton bound implies nonnegativity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp.Setting
open Series
variable {M : Model} {a : Triple} {P : Setting M a}
  {R : Finset (Submodule ℝ M.X)} (L : ∀ j, P.Lists j R)

def deficit (j : Sensor) : ℝ := finrank ℝ (M.visible a j) - (L j).Z.ent - a j

def mixedGrid (S : Finset Sensor) (j : Sensor) :=
  if j ∈ S then (L j).Z else P.localGrid j

theorem mixed_mem (S : Finset Sensor) (j : Sensor) (i : Stage)
    (t : (mixedGrid L S j).sample.I i) :
    (mixedGrid L S j).X i t ∈ M.visible a j := by
  revert t
  unfold mixedGrid
  by_cases h : j ∈ S
  · rw [ite_eq_left h]
    exact (L j).mem i
  · rw [ite_eq_right h]
    exact fun t => ((full P.W (M.visible a j)).X i t).property

def localNoise (S : Finset Sensor) := P.base.plus (pack (mixedGrid L S)).neg

theorem noise_mem (S : Finset Sensor) (j : Sensor) (i : Stage)
    (t : (localNoise L S).sample.I i) :
    (localNoise L S).X i t j ∈ M.visible a j :=
  (M.visible a j).add_mem (P.base_visible j i t.1)
    ((M.visible a j).neg_mem (pack_mem (mixedGrid L S) (M.visible a) (mixed_mem L S) j i t.2))

theorem noise_cap (S : Finset Sensor) :
    (localNoise L S).ent ≤ ∑ j, (finrank ℝ (M.visible a j) : ℝ) := by
  have h : (localNoise L S).Below (pack (P.localGrid)) :=
    below_pack _ fun j => below_grid_of_mem _ (noise_mem L S j)
  refine h.mono.trans_eq ?_
  simp only [pack_ent,localGrid,ent_grid]

theorem noise_gain (S : Finset Sensor) :
    (∑ j, (finrank ℝ (M.visible a j) : ℝ)) - ∑ j ∈ S, deficit L j ≤
      (localNoise L S).ent := by
  have hl := P.joint_noise L (mixedGrid L S) S (fun j hj => ite_eq_left hj)
  apply le_trans (le_of_eq ?_) hl
  have he : (∑ j ∈ S, a j) = ∑ j, if j ∈ S then a j else (0:ℝ) := by simp
  have hd : (∑ j ∈ S, deficit L j) = ∑ j, if j ∈ S then deficit L j else (0:ℝ) := by simp
  rw [he,hd,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold mixedGrid deficit
  split
  · ring
  · rw [localGrid,Series.ent_grid,sub_zero,zero_add]

theorem deficit_nonneg : 0 ≤ deficit L := by
  intro j
  have h := (noise_gain L {j}).trans (noise_cap L {j})
  rw [Finset.sum_singleton] at h
  change 0 ≤ deficit L j
  linarith

end ThreeSensors.Asymp.Setting
