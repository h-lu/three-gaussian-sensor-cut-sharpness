module

public import Solution.Perturb
public import Solution.Kraft

/-! A finite packing bound with a loss on points where a message collision
cannot be ruled out. We condition on the common center and all four seeds. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory InformationTheory Real
namespace ThreeSensors
variable {I : Type} [Fintype I] [Nonempty I]

theorem log_card_nonneg (I : Type) [Fintype I] [Nonempty I] :
    0 ≤ log (Fintype.card I) :=
  log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))

theorem packing {ι : Type} [Fintype ι] {A : ι → Set Word}
    (h : ∀ i, IsPrefixFree (A i)) (h' : ∀ i, [] ∉ A i)
    {w : I → ι → Word} (hw : ∀ t i, w t i ∈ A i)
    {p : I → ℝ} (hp : ∀ t, 0 ≤ p t)
    (hinj : ∀ t u, p t < 1 → p u < 1 → w t = w u → t = u) :
    ∑ t, ((1 - p t) * log (Fintype.card I) - log 2 * tupleLength (w t)) ≤
      (Fintype.card I : ℝ) := by
  classical
  let L := (Fintype.card I : ℝ)
  have hL : 0 < L := by unfold L; exact_mod_cast Fintype.card_pos (α := I)
  have hlog := log_card_nonneg I
  let G := Finset.univ.filter fun t => p t < 1
  have hm : ∑ t ∈ G, exp (-log 2 * tupleLength (w t)) ≤ 1 := by
    have hi : Set.InjOn w G := fun t ht u hu => hinj t u
      (Finset.mem_filter.mp ht).2 (Finset.mem_filter.mp hu).2
    have he := tuple_kraft h h' (s := G.image w) (by
      intro a ha
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
      exact hw _)
    rwa [Finset.sum_image hi] at he
  calc
    _ ≤ ∑ t ∈ G, L * exp (-log 2 * tupleLength (w t)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun t _ => ?_
      split
      · rw [← exp_log hL,← exp_add]
        apply le_trans _ (add_one_le_exp _)
        dsimp [L]
        nlinarith [mul_nonneg (hp t) hlog]
      · exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog).trans
          (mul_nonneg log_two_pos.le (tupleLength_nonneg _)))
    _ ≤ L := by rw [← Finset.mul_sum]; exact mul_le_of_le_one_right hL.le hm

namespace Model
variable {M : Model} {ε : ℝ} {c : M.Policy}

theorem Centers.sampled_bound {ι : Type} [Fintype ι] (j : ι → Sensor) (P : M.Centers ε) [IsProbabilityMeasure M.μ]
    (hc : M.FiniteLengths c) {y : I → ι → M.X} (hy : ∀ t i, ‖y t i‖ ≤ P.δ)
    {p : I → M.Trial → ℝ} (hp : ∀ t ω, 0 ≤ p t ω)
    (hi : ∀ t, Integrable (p t) P.ρ ∧ (∫ ω, p t ω ∂P.ρ) ≤ ε)
    (hinj : ∀ ω t u, p t ω < 1 → p u ω < 1 →
      (∀ i, M.messages c (M.move (y t i) ω) (j i) = M.messages c (M.move (y u i) ω) (j i)) →
      t = u) :
    (1 - 2 * ε) * log (Fintype.card I) ≤ log 2 * (∑ i, M.lengths c (j i)) + 1 := by
  let w t ω i := M.messages c (M.move (y t i) ω) (j i)
  let L := (Fintype.card I : ℝ)
  let f t ω := (1 - p t ω) * log L - log 2 * tupleLength (w t ω)
  have hw t : Integrable (fun ω => tupleLength (w t ω)) P.ρ ∧
      (∫ ω, tupleLength (w t ω) ∂P.ρ) ≤ ∑ i, M.lengths c (j i) := by
    have hl i := P.lengths_move (hy t i) hc (j i)
    unfold tupleLength
    exact ⟨integrable_finsetSum _ (fun i _ => (hl i).1),
      (integral_finsetSum _ (fun i _ => (hl i).1)).trans_le
        (Finset.sum_le_sum fun i _ => (hl i).2)⟩
  have hf t : Integrable (f t) P.ρ :=
    (((integrable_const _).sub (hi t).1).mul_const _).sub ((hw t).1.const_mul _)
  have hle t : (1 - 2 * ε) * log L - log 2 * (∑ i, M.lengths c (j i)) ≤
      ∫ ω, f t ω ∂P.ρ := by
    unfold f
    have hp₁ : Integrable (fun ω => (1 - p t ω) * log L) P.ρ :=
      ((integrable_const _).sub (hi t).1).mul_const _
    rw [integral_sub hp₁ ((hw t).1.const_mul (log 2)),
      integral_const_mul,integral_mul_const,integral_sub (integrable_const _) (hi t).1,
      integral_const,smul_eq_mul,mul_one]
    exact sub_le_sub (mul_le_mul_of_nonneg_right (by linarith [P.mass,(hi t).2])
      (log_card_nonneg _)) (mul_le_mul_of_nonneg_left (hw t).2 log_two_pos.le)
  have hup : (∫ ω, ∑ t, f t ω ∂P.ρ) ≤ ∫ _ : M.Trial, L ∂P.ρ := by
    refine integral_mono (integrable_finsetSum _ (fun i _ => hf i)) (integrable_const _) fun ω =>
      packing (fun i => c.prefixFree (j i)) (fun i => c.nonemptyWords (j i)) (w := fun t => w t ω)
        (fun _ i => c.send_mem (j i) _) (fun t => hp t ω)
        (fun t u ht hu he => hinj ω t u ht hu (congrFun he))
  rw [integral_finsetSum _ (fun i _ => hf i),integral_const,smul_eq_mul] at hup
  have hmass : P.ρ.real Set.univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top M.law Set.univ) (P.le_law Set.univ)
  have he := (Finset.sum_le_sum (s := Finset.univ) (fun t _ => hle t)).trans
    (hup.trans (mul_le_of_le_one_left (by unfold L; positivity) hmass))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  have hL : 0 < L := by unfold L; exact_mod_cast Fintype.card_pos (α := I)
  exact sub_le_iff_le_add'.mp (le_of_mul_le_mul_left (he.trans_eq (mul_one L).symm) hL)

theorem Centers.packing_bound (P : M.Centers ε) [IsProbabilityMeasure M.μ]
    (hc : M.FiniteLengths c) {y : I → M.X} (hy : ∀ i, ‖y i‖ ≤ P.δ)
    {p : I → M.Trial → ℝ} (hp : ∀ t ω, 0 ≤ p t ω)
    (hi : ∀ t, Integrable (p t) P.ρ ∧ (∫ ω, p t ω ∂P.ρ) ≤ ε)
    (hinj : ∀ ω t u, p t ω < 1 → p u ω < 1 →
      M.messages c (M.move (y t) ω) = M.messages c (M.move (y u) ω) → t = u) :
    (1 - 2 * ε) * log (Fintype.card I) ≤ log 2 * (∑ i, M.lengths c i) + 1 := by
  exact P.sampled_bound id hc (y := fun t _ => y t) (fun t _ => hy t) hp hi
    (fun ω t u ht hu he => hinj ω t u ht hu (funext he))

end Model
end ThreeSensors
