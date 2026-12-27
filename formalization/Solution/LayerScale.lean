module

public import Solution.Refinement

/-! Deterministic scale progression from one target layer to the next. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FieldCode
open Model

def scaleAt (Q δ S A : ℝ) (j : ℕ) := Q * (S * A^j) / |δ|

theorem predict {Q δ S A v : ℝ} (hQ : 0 < Q) (hδ : δ ≠ 0) {j : ℕ}
    (hv : |S * A^j * v| ≤ 1) : |δ * (scaleAt Q δ S A j * v)| ≤ Q := by
  rw [abs_mul,abs_mul,scaleAt,abs_div,abs_mul,abs_abs,abs_of_pos hQ]
  calc
    _ = Q * |S * A^j * v| := by simp only [abs_mul]; field_simp
    _ ≤ _ := mul_le_of_le_one_right hQ.le hv

theorem advance {Q δ S A H v : ℝ} (hQ : 0 < Q) (hδ : δ ≠ 0) (hA : 0 < A)
    (hg : H * |δ| * A ≤ Q) {j : ℕ} (hv : |scaleAt Q δ S A j * v| ≤ H) :
    |S * A^(j+1) * v| ≤ 1 := by
  apply le_of_mul_le_mul_left _ hQ
  rw [mul_one]
  calc
    Q * |S * A^(j+1) * v| = |scaleAt Q δ S A j * v| * |δ| * A := by
      simp only [pow_succ,scaleAt,abs_mul,abs_div,abs_abs,abs_of_pos hQ,abs_of_pos hA]
      field_simp
    _ ≤ H * |δ| * A := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv (abs_nonneg _)) hA.le
    _ ≤ _ := hg

theorem iterate_layers {Q δ S A H : ℝ} (hQ : 0 < Q) (hδ : δ ≠ 0) (hA : 0 < A)
    (hg : H * |δ| * A ≤ Q) {l n : ℕ} {v : Vec n}
    (hi : Accurate S v)
    (h : ∀ j : Fin l, (∀ i, |δ * (scaleAt Q δ S A j.val * v i)| ≤ Q) →
      ∀ i, |scaleAt Q δ S A j.val * v i| ≤ H) :
    Accurate (S * A^l) v := by
  suffices ∀ j, j ≤ l → Accurate (S * A^j) v from this l le_rfl
  intro j hj
  induction j with
  | zero => simpa using hi
  | succ j ih =>
    have he := ih (Nat.le_of_succ_le hj)
    have hu := h ⟨j,hj⟩ (fun i => predict hQ hδ (he i))
    exact fun i => advance hQ hδ hA hg (hu i)

end ThreeSensors.FieldCode
