module

public import Solution.Frame

/-! From local translate labels to a uniform cell diameter on X. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module MeasureTheory
namespace ThreeSensors.Model.Frame
open Offsets
variable {M : Model} {d e n k : ℕ} {A : M.Frame e} {K : ℝ}
  {F : Family M d} {l : Counts} {g : Slot l → Coords d}

theorem Bound.local_sep (hk : A.Bound K) (hs : F.Separated A.π k (6*K) g)
    {i : Sensor} {x y : Digits l} (hx : x ∈ digitSet l k i) (hy : y ∈ digitSet l k i)
    (h : ‖A.get i (F.output g i x) - A.get i (F.output g i y)‖ ≤ 1) : x = y := by
  apply hs.local_inj hx hy
  have he := hk.proj i (A.get i (F.output g i x) - A.get i (F.output g i y))
  rw [map_sub (A.put i),A.recover _ _ (F.output_mem hx),A.recover _ _ (F.output_mem hy)] at he
  exact he.trans ((mul_le_of_le_one_right hk.pos.le h).trans (by linarith [hk.pos]))

theorem norm_sum_three {E : Type} [NormedAddCommGroup E] {u : Sensor → E} {C : ℝ}
    (h : ∀ i, ‖u i‖ ≤ C) : ‖∑ i, u i‖ ≤ 3 * C := by
  rw [Fin.sum_univ_three]
  exact (norm_add_le_of_le (norm_add_le_of_le (h 0) (h 1)) (h 2)).trans_eq (by ring)

theorem Bound.diameter (hk : A.Bound K) (hs : F.Separated A.π k (6*K) g)
    {x y : M.X} {a b : Sensor → Digits l}
    (ha : ∀ i, a i ∈ digitSet l k i) (hb : ∀ i, b i ∈ digitSet l k i)
    (he : ∀ i, ‖(2:ℝ)^n • (A.observed i x - A.observed i y) -
      (A.get i (F.output g i (a i)) - A.get i (F.output g i (b i)))‖ ≤ 2) :
    ‖(2:ℝ)^n • (M.F x - M.F y)‖ ≤ 6 * K := by
  let u i := (2:ℝ)^n • (A.observed i x - A.observed i y) -
    (A.get i (F.output g i (a i)) - A.get i (F.output g i (b i)))
  have hu (i) : ‖u i‖ ≤ 2 := he i
  let W := ∑ i, (F.output g i (a i) - F.output g i (b i))
  have eq : ∑ i, A.put i (u i) = M.B ((2:ℝ)^n • (M.F x - M.F y)) - W := by
    have hl (i) : A.put i (u i) =
        (2:ℝ)^n • (A.put i (A.observed i x) - A.put i (A.observed i y)) -
          (F.output g i (a i) - F.output g i (b i)) := by
      simp only [u,map_sub,map_smul,A.recover _ _ (F.output_mem (ha i)),
        A.recover _ _ (F.output_mem (hb i))]
    simp only [hl,Finset.sum_sub_distrib,← Finset.smul_sum,A.sum_put,W,map_smul,map_sub]
  have hp : ‖A.π W‖ ≤ 6*K := by
    have h := congrArg A.π eq
    rw [map_sum,map_sub,A.kill,zero_sub] at h
    rw [← norm_neg,← h]
    exact (norm_sum_three (C := K*2) fun i =>
      (hk.proj i _).trans (mul_le_mul_of_nonneg_left (hu i) hk.pos.le)).trans_eq (by ring)
  have hz : W = 0 := hs.exact_sum ha hb hp
  have h := congrArg A.read eq
  rw [map_sum,hz,sub_zero,A.inverse] at h
  rw [← h]
  exact (norm_sum_three (C := K*2) fun i =>
    (hk.read i _).trans (mul_le_mul_of_nonneg_left (hu i) hk.pos.le)).trans_eq (by ring)

theorem Bound.code (hk : A.Bound K) (hs : F.Separated A.π k (6*K) g)
    (hsize : ∀ i, ∀ a ∈ digitSet l k i, ‖A.get i (F.output g i a)‖ ≤ 2^n)
    (w : Sensor → ℕ) (hw : ∀ i, ((n+2)*M.uDim i+1) * 2^((n+3)*M.uDim i) ≤
      2^(w i) * 2^(k * places l i)) :
    ∃ L : M.Codes,
      (∀ x y, M.report L x = M.report L y → ‖(2:ℝ)^n • (M.F x - M.F y)‖ ≤ 6*K) ∧
      ∀ i (ω : M.Trial), M.bits (M.policy L) i ω ≤
        w i + (M.uDim i+1:ℝ) * (K*‖ω.1‖+3) := by
  choose c hc he using fun i => Quantize.translate_word
    (f := fun a => A.get i (F.output g i a)) (w := w i)
    ⟨0,zero_digits l k i⟩ (hsize i) (fun _ hx _ hy => hk.local_sep hs hx hy)
    (by rw [card_digitSet]; exact hw i)
  let L : M.Codes := fun i => (c i).pull (A.localMap i)
    (A.localMap i).continuous_of_finiteDimensional.measurable
  refine ⟨L,fun x y h => ?_,fun i ω => ?_⟩
  · choose a ha b hb ht using fun i => he i (A.observed i x) (A.observed i y) (congrFun h i)
    exact hk.diameter hs ha hb ht
  · apply (hc i (A.observed i ω.1)).trans
    have hl : ‖A.observed i ω.1‖ ≤ K * ‖ω.1‖ := (hk.localMap i _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm ω.1.val i) hk.pos.le)
    gcongr

end ThreeSensors.Model.Frame
