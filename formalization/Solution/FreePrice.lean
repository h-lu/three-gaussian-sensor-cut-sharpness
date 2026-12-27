module

public import Solution.TwoConverse
public import Solution.PriceLower

/-! At a zero price the unpaid link need not have a bounded rate along
optimizing sequences. We construct a finite program witness at the exact
lower limiting cost, using only convergence on positively priced links. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology ENNReal
namespace ThreeSensors.Model
variable {M : Model} {p a : Triple}

theorem Valid.free_witness (h : M.Valid) (hp : 0 ≤ p) (hz : ∃ k, p k = 0) :
    ∃ a ∈ M.cuts ∩ M.program, cost p a = (M.lowerCost p).toReal := by
  obtain ⟨k,hk⟩ := hz
  obtain ⟨o,rfl⟩ := Order3.exists_last k
  obtain ⟨r,w,hn,ht,he⟩ := h.price_limits hp
  let a (i : Sensor) := if p i = 0 then M.m i + 3 * (M.s : ℝ) else w i
  have ha : 0 ≤ a := fun i => ite_nonneg (by positivity) (hn i)
  have hu (i) (hi : p i ≠ 0) : r.upper i (a i) := by
    rw [show a i = w i from ite_eq_right hi]
    exact r.upper_of_tendsto (ht i ((hp i).lt_of_ne (Ne.symm hi)))
  have hl (i) (hi : p i = 0) : 3 * (M.s : ℝ) ≤ a i := by
    simp [a,hi]
  have hc : a ∈ M.cuts := by
    intro S
    by_cases hz : ∃ i ∈ S, p i = 0
    · obtain ⟨i,hi,hz⟩ := hz
      have hle := Finset.single_le_sum (f := a) (fun j _ => ha j) hi
      exact (Nat.cast_le.mpr (M.cutRank_le _)).trans
        (le_trans (by linarith [show (0:ℝ) ≤ M.s by positivity]) ((hl i hz).trans hle))
    · obtain ⟨K,_,hK⟩ := h.cut_bound S
      exact r.sum_upper_const (K := K) (fun i hi => hu i (fun e => hz ⟨i,hi,e⟩))
        (.of_forall fun n => hK _ _ (r.finite n) (r.meets n))
  have hs : M.sideRate o.k true ≤ a o.k := by simp [a,hk,sideRate]
  refine ⟨a,⟨hc,?_⟩,Eq.trans ?_ he⟩
  · by_cases hpos : p o.i ≠ 0 ∧ p o.j ≠ 0
    · exact r.two_program h (M.determines_free o) (hu _ hpos.1) (hu _ hpos.2) (by simp) hs
    obtain ⟨T,_,hT⟩ := M.exists_rest true o
    have hpr (o : Order3) : (M.privateRank o.k o.j true : ℝ) ≤ a o.i := by
      rw [privateRank_eq]
      simpa using hc {o.i}
    refine (M.determines_free o).program hT (hpr o) (hpr o.swap) hs ?_
    have hd (U : Submodule ℝ (Vec M.s)) : (finrank ℝ U : ℝ) ≤ M.s :=
      Nat.cast_le.mpr (U.finrank_le.trans_eq (finrank_vec _))
    have hx : (M.privateRank o.k o.j true : ℝ) ≤ M.s := hd _
    have hy : (M.privateRank o.k o.i true : ℝ) ≤ M.s := hd _
    have hz' : p o.i = 0 ∨ p o.j = 0 := by tauto
    rcases hz' with hi|hj
    · linarith [hl _ hi,hd T,show 0 ≤ a o.j from ha o.j]
    · linarith [hl _ hj,hd T,show 0 ≤ a o.i from ha o.i]
  · exact Finset.sum_congr rfl fun i _ => by by_cases hi : p i = 0 <;> simp [a,hi]

theorem Valid.free_face (h : M.Valid) (hp : 0 ≤ p) (hz : ∃ k, p k = 0)
    (he : M.lowerCost p = ENNReal.ofReal (M.cutMinimum p)) :
    (M.face p ∩ M.program).Nonempty := by
  obtain ⟨a,⟨hc,ha⟩,he'⟩ := h.free_witness hp hz
  rw [he,ENNReal.toReal_ofReal (M.cutMinimum_nonneg hp)] at he'
  exact ⟨a,⟨hc,he'⟩,ha⟩

end ThreeSensors.Model
