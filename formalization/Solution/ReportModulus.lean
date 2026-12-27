module

public import Solution.ExactDecoder

/-! A modulus linear in Q identifies one target layer. The decoder is
fixed before the modulus, multiplier and samples are chosen. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode.Exact
variable {M : Model} {K : FieldOfData} [FiniteDimensional ℚ K] {l : ℕ} {a : Triple}
  (e : Exact M K l a)

def Congruent (d m : ℕ) (w : Batch M K l) : Prop :=
  ∃ z, e.allWhole z ∧ (d : ℚ) • e.reports w = (m : ℚ) • z

theorem modulus (h : Defined M K) (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q : ℝ} {m : ℕ} {δ : K} {w : Batch M K l},
      0 < Q → C*Q < m → δ ≠ 0 → Short K Q δ → w ∈ batchDomain M K l →
      e.Congruent d m (δ • w) → ∀ (j : Fin l) (x : M.X), Near (layer w j) x.val →
      (∀ i, |(δ : ℝ) * M.F x i| ≤ Q) → target M K (layer w j) = 0 := by
  obtain ⟨f,hf⟩ := e.decoder
  let B (b : Index M K l) := d * window (targetRow M K b.2.1) (basis K b.2.2)
  obtain ⟨C,hC,hh⟩ := e.reports_grid.detect f B
  refine ⟨C,hC,?_⟩
  rintro Q m δ w hQ hm hn hδ hw ⟨z,hz,he⟩ j x hx hv
  funext i
  apply mul_left_cancel₀ hn
  rw [Pi.zero_apply,mul_zero]
  apply (dual K).injective
  rw [map_zero]
  funext k
  let b : Index M K l := (j,i,k)
  let v := δ * target M K (layer w j) i
  have hi : (m : ℚ) * f b z = d * dual K v k := by
    have hw' := (batchDomain M K l).smul_mem δ hw
    have hu := congrArg (f b) he
    rw [map_smul,hf b _ hw',map_smul (f b),smul_eq_mul,smul_eq_mul] at hu
    rw [← hu]
    change (d : ℚ) * dual K (target M K (δ • layer w j) i) k = _
    rw [map_smul]
    rfl
  have hwin : |(dual K v k : ℝ)| ≤ Q * window (targetRow M K i) (basis K k) :=
    short_error (h.matches_target x i) hx (basis K k) hQ hδ (hv i)
  have hzero : (m : ℚ) * f b z = 0 := by
    apply hh hQ hm b z hz
    rw [hi,Rat.cast_mul,Rat.cast_natCast,abs_mul,Nat.abs_cast]
    exact (mul_le_mul_of_nonneg_left hwin (Nat.cast_nonneg d)).trans_eq
      (mul_left_comm (d : ℝ) Q _)
  exact (mul_eq_zero.mp (hi.symm.trans hzero)).resolve_left (by positivity)

end ThreeSensors.FieldCode.Exact
