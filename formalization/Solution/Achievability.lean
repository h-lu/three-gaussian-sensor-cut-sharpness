module

public import Solution.BitWidth

/-! The general real coding theorem. First absorb a positive rate slack,
then remove it with the all-real-precision characterization of Along. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
namespace ThreeSensors.Model
variable {M : Model} {a : Triple}

theorem overhead_of_multiples [IsProbabilityMeasure M.μ] (ha : 0 ≤ a) {r : ℕ} (hr : 0 < r)
    (K : ℝ) (t : Sensor → M.Trial → ℝ) (ht : ∀ i, Integrable (t i) M.law)
    (hc : ∀ᶠ b : ℕ in atTop, ∃ L : M.Codes,
      (∀ x y, M.report L x = M.report L y → ‖(2 : ℝ)^(r*b) • (M.F x - M.F y)‖ ≤ K) ∧
      ∀ i ω, M.bits (M.policy L) i ω ≤ a i * ((r*b : ℕ) : ℝ) + t i ω) :
    M.BoundedOverhead a := by
  have hb : Tendsto (fun n : ℕ => n / r + 1) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b*r)] with n hn
    exact ((Nat.le_div_iff_mul_le hr).mpr hn).trans (Nat.le_succ _)
  refine overhead_of_scaled_codes ha K (fun i ω => a i * r + t i ω)
    (fun i => (integrable_const _).add (ht i)) ?_
  filter_upwards [hb.eventually hc] with n hn
  obtain ⟨L,he,hl⟩ := hn
  refine ⟨L,fun x y h => ?_,fun i ω => (hl i ω).trans ?_⟩
  · apply le_trans _ (he x y h)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
      (Nat.lt_mul_div_succ n hr).le) (norm_nonneg _)
  · have hle : r*(n/r+1) ≤ n+r := by
      rw [Nat.mul_add,mul_one,Nat.mul_comm r]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have hle' : ((r*(n/r+1) : ℕ) : ℝ) ≤ n + (r:ℝ) := by exact_mod_cast hle
    rw [← add_assoc,← mul_add]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hle' (ha i)) _

open Offsets

theorem Valid.overhead_with_slack (h : M.Valid) (ha : a ∈ M.program) {ε : ℝ} (he : 0 < ε) :
    M.BoundedOverhead (fun i => a i + ε) := by
  let := h.prob
  obtain ⟨ha,z,s,hz,hD⟩ := mem_program_iff.mp ha
  obtain ⟨k,hk⟩ := choose_k M he
  obtain ⟨d,⟨F⟩⟩ := family M
  obtain ⟨e,⟨A⟩⟩ := frame M
  obtain ⟨K,hK⟩ := A.bound
  have hp := hK.pos
  obtain ⟨H,hH,hg⟩ := F.choose A.ker hz k (show 0 ≤ 6*K by positivity)
  let t (i : Sensor) (ω : M.Trial) :=
    spare (M.uDim i) k + 1 + ((M.uDim i:ℝ)+1) * (K*‖ω.1‖ + 3)
  have ht (i) : Integrable (t i) M.law := (integrable_const _).add
    ((((h.2.2.1.norm.comp_fst seedLaw).const_mul K).add (integrable_const (3:ℝ))).const_mul _)
  have hn : ∀ i, 0 ≤ a i + ε := fun i => add_nonneg (ha i) he.le
  refine overhead_of_multiples hn (r := k+5) (by omega) (6*K) t ht ?_
  filter_upwards [hg,F.size A hz k hH,width_ok ha hD hk] with b hb hb' hw
  obtain ⟨g,hg',hs⟩ := hb
  obtain ⟨L,hl,hb⟩ := hK.code hs (hb' g hg') _ hw
  refine ⟨L,hl,fun i ω => (hb i ω).trans ?_⟩
  unfold t
  rw [← add_assoc]
  exact add_le_add_left (width_le _ _ _ (hn i)) _

theorem Valid.program_uniform (h : M.Valid) : M.program ⊆ M.full M.Uniform := by
  intro a ha
  refine full_iff.mpr ⟨ha.1,fun ε he => ?_⟩
  have he' : 0 < ε/2 := half_pos he
  have hh := (h.overhead_with_slack ha he').full (fun i => add_nonneg (ha.1 i) he'.le)
  filter_upwards [(full_iff.mp hh).2 _ he'] with b hb
  obtain ⟨c,hc,hu,hr⟩ := hb
  exact ⟨c,hc,hu,fun i => (hr i).trans_eq (by ring)⟩

theorem Valid.program_mse (h : M.Valid) : M.program ⊆ M.full M.MSE := by
  let := h.prob
  exact h.program_uniform.trans M.full_uniform_subset_mse

theorem Valid.program_ae (h : M.Valid) : M.program ⊆ M.full M.AlmostSure :=
  h.program_uniform.trans M.full_uniform_subset_ae

end ThreeSensors.Model
