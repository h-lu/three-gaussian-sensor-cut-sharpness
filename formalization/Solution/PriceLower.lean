module

public import Solution.CutBound
public import Solution.PriceSequence

/-! Operational price bounds valid on the entire nonnegative orthant. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology ENNReal
namespace ThreeSensors.Model
variable {M : Model} {p a : Triple}

theorem Valid.lower_witness (h : M.Valid) (hp : 0 ≤ p) :
    ∃ a ∈ M.cuts, cost p a = (M.lowerCost p).toReal := by
  obtain ⟨r,w,hn,ht,he⟩ := h.price_limits hp
  let a (i : Sensor) := if p i = 0 then (M.s : ℝ) else w i
  have ha : 0 ≤ a := fun i => ite_nonneg (Nat.cast_nonneg _) (hn i)
  refine ⟨a,fun S => ?_,Eq.trans ?_ he⟩
  · by_cases hz : ∃ i ∈ S, p i = 0
    · obtain ⟨i,hi,hz⟩ := hz
      have hle := Finset.single_le_sum (f := a) (fun j _ => ha j) hi
      rw [show a i = M.s from ite_eq_left hz] at hle
      exact (Nat.cast_le.mpr (M.cutRank_le _)).trans hle
    · obtain ⟨K,_,hK⟩ := h.cut_bound S
      apply r.sum_upper_const (K := K) _ (.of_forall fun n => hK _ _ (r.finite n) (r.meets n))
      intro i hi
      have hne : p i ≠ 0 := fun he => hz ⟨i,hi,he⟩
      rw [show a i = w i from ite_eq_right hne]
      exact r.upper_of_tendsto (ht i ((hp i).lt_of_ne (Ne.symm hne)))
  · exact Finset.sum_congr rfl fun i _ => by by_cases hi : p i = 0 <;> simp [a,hi]

theorem Valid.cutMinimum_le_lowerCost (h : M.Valid) (hp : 0 ≤ p) :
    ENNReal.ofReal (M.cutMinimum p) ≤ M.lowerCost p := by
  obtain ⟨a,ha,he⟩ := h.lower_witness hp
  exact (ENNReal.ofReal_le_iff_le_toReal (h.lowerCost_lt_top hp).ne).mpr
    ((cutMinimum_le hp ha).trans_eq he)

theorem Valid.price_face_limit (h : M.Valid) (hp : 0 ≤ p) (ha : a ∈ M.face p)
    (ha' : a ∈ M.full M.MSE) :
    Tendsto (M.normalizedCost p) atTop (𝓝 (ENNReal.ofReal (M.cutMinimum p))) := by
  rw [← ha.2]
  exact h.price_limit hp ha' (by rw [ha.2]; exact h.cutMinimum_le_lowerCost hp)

theorem Valid.positive_face (h : M.Valid) (hp : ∀ i, 0 < p i)
    (he : M.lowerCost p = ENNReal.ofReal (M.cutMinimum p)) :
    ∃ a ∈ M.face p, a ∈ M.sequential M.MSE ∩ M.minimal := by
  obtain ⟨a,ha,hc⟩ := h.price_positive hp
  rw [he,ENNReal.toReal_ofReal (M.cutMinimum_nonneg (fun i => (hp i).le))] at hc
  have hf : a ∈ M.face p := ⟨h.sequential_subset_cuts ha,hc⟩
  exact ⟨a,hf,ha,M.face_minimal hp hf⟩

end ThreeSensors.Model
