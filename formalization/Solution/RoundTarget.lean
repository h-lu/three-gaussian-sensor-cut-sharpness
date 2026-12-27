module

public import Solution.RoundSupport

/-! Multiplying by the short element gives an O(Q) prediction window
in every rational coordinate, even for the unbounded formal copies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable {M : Model} {K : FieldOfData} [FiniteDimensional ℚ K]

def window (g : Data M K →ₗ[K] K) (c : K) : ℝ :=
  (∑ i, allowance g (c * basis K i)) + |(c : ℝ)|

theorem short_error {g : Data M K →ₗ[K] K} {r : Readings M.m} {v : ℝ}
    {w : Data M K} (hm : Matches g r v) (hw : Near w r) (c : K)
    {Q : ℝ} (hQ : 0 < Q) {δ : K} (hd : Short K Q δ) (hv : |(δ : ℝ)*v| ≤ Q) :
    |(τ K (c * (δ * g w)) : ℝ)| ≤ Q * window g c := by
  have he := (short_bound (defect (g w) v) hd c).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
      relation_error hm hw (c * basis K i))) hQ.le)
  rw [defect_apply,IntermediateField.coe_mul,mul_assoc c,mul_assoc (c : ℝ)] at he
  have hb := (abs_sub_abs_le_abs_sub (τ K (c * (δ * g w)) : ℝ)
    ((c : ℝ) * ((δ : ℝ)*v))).trans he
  rw [abs_mul] at hb
  unfold window
  linarith only [hb,mul_le_mul_of_nonneg_left hv (abs_nonneg (c : ℝ))]

theorem Defined.target_bound (h : Defined M K) :
    ∃ H : ℝ, 0 < H ∧ ∀ (x : M.X) (w : Data M K), Near w x.val → target M K w = 0 →
      ∀ j, |M.F x j| ≤ H := by
  obtain ⟨U,hU⟩ := Finite.bddAbove_range (fun j => allowance (targetRow M K j) 1)
  refine ⟨max 1 U,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x w hw ht j => ?_⟩
  have hz : targetRow M K j w = 0 := congrFun ht j
  have he := relation_error (h.matches_target x j) hw (1 : K)
  apply le_trans _ ((hU (Set.mem_range_self j)).trans (le_max_right _ _))
  simpa [defect_apply,hz] using he

end ThreeSensors.FieldCode
