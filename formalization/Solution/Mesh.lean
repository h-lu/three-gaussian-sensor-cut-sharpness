module

public import Solution.Graph

/-! Finite grids in maximum-norm coordinates, and counting neighbors of a point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter Real
open scoped Topology
namespace ThreeSensors

abbrev Coords (d : ℕ) := Fin d → ℝ
abbrev Mesh (d n : ℕ) := Fin d → Fin n

@[simp] theorem finrank_coords (d : ℕ) : finrank ℝ (Coords d) = d := by
  rw [finrank_pi,Fintype.card_fin]

@[simp] theorem card_mesh (d n : ℕ) : Fintype.card (Mesh d n) = n^d := by
  simp [Mesh]

namespace Mesh
variable {d n : ℕ} {h r : ℝ}

def point (h : ℝ) (x : Mesh d n) : Coords d := fun i => h * (x i).val

theorem norm_point (hh : 0 ≤ h) (x : Mesh d n) : ‖point h x‖ ≤ h * n := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  change ‖h * ((x i).val : ℝ)‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (x i).isLt.le) hh

def step (x y : Mesh d n) (i : Fin d) := ((y i).val : ℤ) - (x i).val

theorem step_inj (x : Mesh d n) : Function.Injective (step x) := by
  intro y z he
  funext i
  have h := congrFun he i
  simp only [step,sub_left_inj,Int.natCast_inj] at h
  exact Fin.ext h

theorem step_le (hh : 0 < h) {x y : Mesh d n} (hxy : ‖point h y - point h x‖ ≤ r)
    (i : Fin d) : |step x y i| ≤ ⌊r/h⌋ := by
  rw [Int.le_floor,Int.cast_abs,le_div_iff₀ hh]
  have he := (norm_le_pi_norm (point h y - point h x) i).trans hxy
  change ‖h * ((y i).val : ℝ) - h * ((x i).val : ℝ)‖ ≤ r at he
  rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hh,mul_comm] at he
  simpa [step] using he

theorem spacing (hh : 0 < h) {x y : Mesh d n} (hne : y ≠ x) :
    h ≤ ‖point h y - point h x‖ := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have he := step_le hh (x := x) (y := y) le_rfl i
  have hn : step x y i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_injective.ne hi)
  have hu : (1 : ℤ) ≤ |step x y i| := (Int.add_one_le_iff.mpr (abs_pos.mpr hn))
  have hl := Int.le_floor.mp (hu.trans he)
  rw [Int.cast_one,le_div_iff₀ hh,one_mul] at hl
  exact hl

def near (x : Mesh d n) (h r : ℝ) : Finset (Mesh d n) :=
  (Finset.univ.erase x).filter fun y => ‖point h y - point h x‖ ≤ r

theorem near_empty (hh : 0 < h) (x : Mesh d n) (hr : r < h) : near x h r = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro y hy
  obtain ⟨hy,he⟩ := Finset.mem_filter.mp hy
  exact hr.not_ge ((spacing hh (Finset.ne_of_mem_erase hy)).trans he)

theorem card_near (hh : 0 < h) (x : Mesh d n) (hr : h ≤ r) :
    ((near x h r).card : ℝ) ≤ (3 * (r/h))^d := by
  let l := ⌊r/h⌋
  let S := Finset.Icc (-l) l
  have hle : (near x h r).card ≤ (Fintype.piFinset (fun _ : Fin d => S)).card := by
    apply Finset.card_le_card_of_injOn (step x) _ (step_inj x).injOn
    intro y hy
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr
      (abs_le.mp (step_le hh (Finset.mem_filter.mp hy).2 i))
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hle
  apply (Nat.cast_le (α := ℝ)).mpr hle |>.trans
  rw [Nat.cast_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  have h₁ : 1 ≤ r/h := (one_le_div hh).mpr hr
  have h₂ : 0 ≤ l := Int.floor_nonneg.mpr (zero_le_one.trans h₁)
  rw [show S = Finset.Icc (-l) l from rfl,Int.card_Icc,← Int.cast_natCast,
    Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [show (l : ℝ) ≤ r/h from Int.floor_le _]

theorem card_near_two (hh : 0 < h) (x : Mesh d n) (hd : d ≤ 2) :
    ((near x h r).card : ℝ) ≤ 9 * (r/h)^2 := by
  rcases le_or_gt h r with hr | hr
  · have h₁ : 1 ≤ r/h := (one_le_div hh).mpr hr
    exact (card_near hh x hr).trans ((pow_le_pow_right₀ (by linarith) hd).trans_eq
      (by ring))
  · rw [near_empty hh x hr,Finset.card_empty,Nat.cast_zero]
    positivity

/-- With any fixed positive spacing factor and radius, a mesh has
asymptotically one bit per unit precision per coordinate. -/
theorem size {H R : ℝ} (hH : 0 < H) (hR : 0 < R) :
    ∃ K : ℝ, ∀ᶠ b : ℝ in atTop, ∃ n : ℕ, 0 < n ∧
      (H / (2 : ℝ)^b) * n ≤ R ∧ b * log 2 - K ≤ log (n : ℝ) := by
  let c := R/(2*H)
  have hc : 0 < c := by unfold c; positivity
  have ht : Tendsto (fun b : ℝ => c * (2 : ℝ)^b) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one _ (by norm_num : (1 : ℝ) < 2)).const_mul_atTop hc
  refine ⟨-log c,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with b hb
  let n := ⌊2 * (c * (2 : ℝ)^b)⌋₊
  have hle : c * (2 : ℝ)^b ≤ n := by
    have h : 2 * (c * (2 : ℝ)^b) < (n : ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hn : (1 : ℝ) ≤ n := hb.trans hle
  refine ⟨n,by exact_mod_cast hn,?_,?_⟩
  · refine (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity)).trans_eq ?_
    unfold c
    field_simp
  · have := Real.log_le_log (by positivity) hle
    rw [Real.log_mul hc.ne' (by positivity),Real.log_rpow (by norm_num)] at this
    linarith

end Mesh
end ThreeSensors
