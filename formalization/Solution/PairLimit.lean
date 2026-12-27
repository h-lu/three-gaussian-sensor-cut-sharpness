module

public import Solution.PairBound

/-! Removal of the finite-sample penalties along an arbitrary sequence. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace ThreeSensors.Model.RationalPair
open FD
variable {M : Model} {o : Order3} {r : ℚ} {d l : ℕ}
  (C : M.RationalPair o r d l) {a : Triple} {x y z : ℝ}

include C in
theorem run_bound (h : M.Valid) (s : M.Run M.MSE) (hi : s.upper o.i x) (hj : s.upper o.j y)
    (hk : s.upper o.k z) : demand r d l ≤ weights r x y z := by
  have t₁ : Tendsto (effective r d l) (𝓝[>] 0) (𝓝 (demand r d l)) := by
    have hh : Continuous (effective r d l) := by unfold effective; fun_prop
    simpa [effective] using hh.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  have t₂ : Tendsto (fun ε : ℝ => weights r (x+ε) (y+ε) (z+ε) + ε) (𝓝[>] 0)
      (𝓝 (weights r x y z)) := by
    have hh : Continuous (fun ε : ℝ => weights r (x+ε) (y+ε) (z+ε) + ε) := by
      unfold weights; fun_prop
    simpa using hh.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply le_of_tendsto_of_tendsto t₁ t₂
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))] with ε he he'
  change 0 < ε at he
  obtain ⟨A,hA⟩ := C.finite_bound h he he'
  have ha : Tendsto (fun n => A / s.b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop s.tendsto
  obtain ⟨n,h₀,h₁,h₂,h₃,h₄⟩ := ((s.tendsto.eventually hA).and
    ((hi ε he).and ((hj ε he).and ((hk ε he).and (ha.eventually_le_const he))))).exists
  have hu := (le_div_iff₀ (s.pos n)).mpr (h₀ _ (s.finite n) (s.meets n))
  rw [add_div] at hu
  refine hu.trans (add_le_add ?_ h₄)
  have hw := weights_mono r h₁ h₂ h₃
  simpa only [Run.rate,weights,add_div,mul_div_assoc] using hw

include C in
theorem small (h : M.Valid) (ha : a ∈ M.sequential M.MSE)
    (hi : a o.i = (d+l : ℝ) - a o.k) (hj : a o.j = (d+l : ℝ) - a o.k) :
    a o.k ≤ l := by
  obtain ⟨s,hs⟩ := sequential_iff_run.mp ha
  have ht := C.run_bound h s (hs _) (hs _) (hs _)
  rw [hi,hj,demand,weights] at ht
  linarith only [ht]

end ThreeSensors.Model.RationalPair
