module

public import Solution.TwoBound
public import Solution.CutBound

/-! Operational converse when one budget is zero or full. The same lower
bounds apply without any length control on a free sensor. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors.Model

variable {M : Model} {o : Order3} {free : Bool} {g l d : ℕ} {a : Triple} {x y : ℝ}

theorem TwoChart.sum_bound (C : M.TwoChart o free g l d) (h : M.Valid) (r : M.Run M.MSE)
    (hi : r.upper o.i x) (hj : r.upper o.j y) (hk : free = false → r.upper o.k 0) :
    (g : ℝ) + l + d ≤ x + y := by
  have ht : Tendsto (fun ε : ℝ => (1 - 2 * ε) * ((g : ℝ)+l+d)) (𝓝[>] 0)
      (𝓝 ((g : ℝ)+l+d)) := by
    simpa using (show Continuous (fun ε : ℝ => (1 - 2 * ε) * ((g : ℝ)+l+d)) by
      fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with ε he he'
  obtain ⟨A,hA⟩ := C.finite_bound h he he'
  have hlim : Tendsto (fun t : ℝ => x + y + 6*t) (𝓝[>] 0) (𝓝 (x+y)) := by
    simpa using (show Continuous (fun t : ℝ => x + y + 6*t) by
      fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have hh : ∀ᶠ n in atTop, sideCharge (M.lengths (r.c n)) o.k free / r.b n ≤ t := by
    cases free
    · simpa only [Run.rate,sideCharge,Bool.false_eq_true,↓reduceIte,zero_add] using hk rfl t ht
    · simp [sideCharge,ht.le]
  have hA' : Tendsto (fun n => A / r.b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop r.tendsto
  obtain ⟨n,h₀,h₁,h₂,h₃,h₄⟩ := ((r.tendsto.eventually hA).and
    ((hi t ht).and ((hj t ht).and (hh.and (hA'.eventually_le_const ht))))).exists
  have hu := (le_div_iff₀ (r.pos n)).mpr (h₀ _ (r.finite n) (r.meets n))
  simp only [add_div,mul_div_assoc] at hu
  unfold Run.rate at h₁ h₂
  linarith

theorem Run.private_bound (r : M.Run M.MSE) (h : M.Valid) (o : Order3) (free : Bool)
    (hi : r.upper o.i x) (hk : free = false → r.upper o.k 0) :
    (M.privateRank o.k o.j free : ℝ) ≤ x := by
  rw [privateRank_eq]
  let a := fun i : Sensor => if i = o.i then x else 0
  cases free
  · obtain ⟨A,_,hA⟩ := h.cut_bound {o.i,o.k}
    have hu := r.sum_upper_const (a := a) (S := {o.i,o.k}) (K := A)
      (d := M.cutRank {o.i,o.k}) (by
        intro i hi'
        simp only [Finset.mem_insert,Finset.mem_singleton] at hi'
        rcases hi' with rfl|rfl
        · simpa [a] using hi
        · simpa [a,o.ik.symm] using hk rfl)
      (.of_forall fun n => hA _ _ (r.finite n) (r.meets n))
    simpa [a,o.ik.symm,o.ik] using hu
  · obtain ⟨A,_,hA⟩ := h.cut_bound {o.i}
    have hu := r.sum_upper_const (a := a) (S := {o.i}) (K := A)
      (d := M.cutRank {o.i}) (by simpa [a] using hi)
      (.of_forall fun n => hA _ _ (r.finite n) (r.meets n))
    simpa [a] using hu

theorem Run.two_program (r : M.Run M.MSE) (h : M.Valid) (hd : M.Determines free o)
    (hi : r.upper o.i (a o.i)) (hj : r.upper o.j (a o.j))
    (hk : free = false → r.upper o.k 0) (hs : M.sideRate o.k free ≤ a o.k) :
    a ∈ M.program := by
  obtain ⟨T,hT,he⟩ := M.exists_rest free o
  obtain ⟨C⟩ := twoChart hT he
  exact hd.program he (r.private_bound h o free hi hk) (r.private_bound h o.swap free hj hk)
    hs (C.sum_bound h r hi hj hk)

theorem Valid.boundary_program (h : M.Valid) (ha : a ∈ M.sequential M.MSE)
    (hs : ∃ i, a i = 0 ∨ (M.m i : ℝ) ≤ a i) : a ∈ M.program := by
  obtain ⟨k,hk⟩ := hs
  obtain ⟨o,rfl⟩ := Order3.exists_last k
  obtain ⟨r,hr⟩ := sequential_iff_run.mp ha
  rcases hk with hk|hk
  · exact r.two_program h (M.determines_of_cuts o (h.sequential_subset_cuts ha) hk)
      (hr _) (hr _) (fun _ => hk ▸ hr o.k) (by simp [sideRate,hk])
  · exact r.two_program h (M.determines_free o) (hr _) (hr _) (by simp) (by simpa [sideRate])

end ThreeSensors.Model
