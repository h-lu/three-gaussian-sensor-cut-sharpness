module

public import Solution.Cells

/-! Bounding the offset radius with one extra bit of scale per layer. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors

theorem affine_le_pow (A B : ℝ) : ∀ᶠ b : ℕ in atTop, A * b + B ≤ 2^b := by
  have h : Tendsto (fun b : ℕ => (A * b + B) / 2^b) atTop (𝓝 (0:ℝ)) := by
    simpa only [pow_one,pow_zero,← mul_div_assoc,mul_one,mul_zero,zero_add,← add_div]
      using ((tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)).const_mul A).add
        ((tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 2)).const_mul B)
  filter_upwards [h.eventually_le_const zero_lt_one] with b hb
  exact (div_le_one (by positivity)).mp hb

namespace Offsets
variable {M : Model} {d e : ℕ} {z : Block → ℝ} {s H : ℝ}

def scale (k b : ℕ) := (k+5)*b

def total (z : Block → ℝ) (s : ℝ) := s + ∑ S, z S

theorem slots_le (hz : M.Admissible z s) (b : ℕ) :
    (Fintype.card (Slot (counts z s b)) : ℝ) ≤ total z s * b := by
  rw [Fintype.card_sigma,Fintype.sum_option,total,add_mul,Finset.sum_mul,Nat.cast_add,Nat.cast_sum]
  simp only [Fintype.card_fin]
  exact add_le_add (Nat.floor_le (mul_nonneg hz.star (Nat.cast_nonneg _)))
    (Finset.sum_le_sum fun S _ => Nat.floor_le (mul_nonneg (hz.ordinary S) (Nat.cast_nonneg b)))

theorem scale_eq (k b : ℕ) : (2:ℝ)^scale k b = 2^b * sampleSize k b := by
  rw [scale,sampleSize,Nat.cast_pow,Nat.cast_ofNat,← pow_add]
  congr 1
  ring

namespace Family
variable (F : Family M d) (A : M.Frame e)

theorem coord_bound : ∃ C : ℝ, 0 < C ∧ ∀ i ν x,
    ‖A.get i (F.give ν i x)‖ ≤ C * ‖x‖ := by
  choose c hc he using fun p : Sensor × Kind => upper_linear ((A.get p.1).comp (F.give p.2 p.1))
  obtain ⟨C,hC⟩ := Finite.bddAbove_range c
  exact ⟨C,(hc (0,none)).trans_le (hC (Set.mem_range_self _)),fun i ν x => (he (i,ν) x).trans
    (mul_le_mul_of_nonneg_right (hC (Set.mem_range_self _)) (norm_nonneg _))⟩

theorem size (hz : M.Admissible z s) (k : ℕ) (hH : 0 < H) :
    ∀ᶠ b : ℕ in atTop, ∀ g : Slot (counts z s b) → Coords d,
      (∀ a, ‖g a‖ ≤ H * sampleSize k b) → ∀ i, ∀ x ∈ digitSet (counts z s b) k i,
        ‖A.get i (F.output g i x)‖ ≤ 2^scale k b := by
  obtain ⟨C,hC,hc⟩ := F.coord_bound A
  filter_upwards [affine_le_pow (total z s * 2^k * C * H) 0] with b hb g hg i x hx
  rw [add_zero] at hb
  rw [output,map_sum]
  let P := H * (sampleSize k b : ℝ)
  have hp : 0 ≤ P := by unfold P; positivity
  calc
    _ ≤ ∑ _ : Slot (counts z s b), (2:ℝ)^k * (C * P) := by
      apply le_trans (norm_sum_le _ _)
      refine Finset.sum_le_sum fun a _ => ?_
      rw [map_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (digit_abs hx _) ((hc _ _ _).trans
        (mul_le_mul_of_nonneg_left (hg a) hC.le)) (norm_nonneg _) (by positivity)
    _ ≤ total z s * b * (2^k * (C * P)) := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (slots_le hz b) (by positivity)
    _ = (total z s * 2^k * C * H * b) * sampleSize k b := by unfold P; ring
    _ ≤ _ := by rw [scale_eq]; exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)

end Family
end Offsets
end ThreeSensors
