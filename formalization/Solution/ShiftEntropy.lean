module

public import Solution.Slice
public import Solution.Saturation
public import Solution.Factor

/-! Small deterministic changes of center preserve normalized label entropies.
The labels may include arbitrary finite lists depending on precision. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter MeasureTheory
open scoped Topology
namespace ThreeSensors.Asymp

theorem Tiny.choose {E : Type} [NormedAddCommGroup E] {I : Stage → Type}
    {x : ∀ i, I i → E} (hx : Tiny x) (u : ∀ i, I i) :
    Tendsto (fun i => x i (u i)) along (𝓝 0) := by
  exact Metric.tendsto_nhds.mpr fun ε hε => (hx _ (half_pos hε)).mono fun i hi => by
    rw [dist_zero_right]
    exact (hi _).trans_lt (half_lt_self hε)

theorem tendsto_map_zero {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {w : Stage → E} (h : Tendsto w along (𝓝 0)) (L : E →ₗ[ℝ] G) :
    Tendsto (fun i => L (w i)) along (𝓝 0) := by
  simpa only [map_zero] using! (L.continuous_of_finiteDimensional.tendsto 0).comp h

namespace Setting
variable {M : Model} {a : Triple} (P : Setting M a) {U V : Sample P.W}

def shift (w : Stage → M.X) (L : Label U) : Label U where
  rel i ω := L.rel i (M.move (w i) ω)
  meas i t u := M.measurable_move (w i) (L.meas i t u)

theorem shift_shift (v w : Stage → M.X) (L : Label U) :
    P.shift v (P.shift w L) = P.shift (fun i => v i + w i) L := by
  apply Label.ext
  intro i ω t u
  have he : M.move (v i + w i) ω = M.move (w i) (M.move (v i) ω) :=
    congrFun (M.move_add _ _) _
  exact (congrArg (fun z => L.rel i z t u) he.symm).to_iff

@[simp] theorem shift_zero (L : Label U) : P.shift 0 L = L := by
  apply Label.ext
  intro i ω t u
  exact (congrArg (fun z => L.rel i z t u) (congrFun M.move_zero ω)).to_iff

@[simp] theorem shift_top (w : Stage → M.X) : P.shift w (⊤ : Label U) = ⊤ := rfl

theorem shift_le {w : Stage → M.X} (hw : Tendsto w along (𝓝 0)) (L K : Label U) :
    (P.shift w L).h (P.shift w K) ≤ L.h K := by
  let := P.valid.prob
  apply P.label_bound
  intro ε he he' C
  filter_upwards [hw.norm.eventually_le_const (by rw [norm_zero]; exact C.pos),
    (P.label_limit L K).eventually_le_const (lt_add_of_pos_right _ he)] with i hi hu
  exact (C.integral_move hi ((L.val K).finite i) (fun _ => FD.h_nonneg _ _)).2.trans
    ((div_le_iff₀ (P.unit_pos i)).mp hu)

theorem shift_h {w : Stage → M.X} (hw : Tendsto w along (𝓝 0)) (L K : Label U) :
    (P.shift w L).h (P.shift w K) = L.h K := by
  refine le_antisymm (P.shift_le hw L K) ?_
  have ht : Tendsto (fun i => -w i) along (𝓝 0) := by simpa using hw.neg
  have he := P.shift_le ht (P.shift w L) (P.shift w K)
  simpa only [shift_shift,neg_add_cancel,show (fun _ : Stage => (0 : M.X)) = 0 from rfl,
    shift_zero] using he

theorem shift_words (w : Stage → M.X) (x : ∀ i, U.I i → M.X) (S : Finset Sensor) :
    P.shift w (P.words x S) = P.words (fun i t => x i t + w i) S := by
  apply Label.ext
  intro i ω t u
  change (P.words x S).rel i (M.move (w i) ω) t u ↔ _
  refine (P.words_rel x S i _ t u).trans (Iff.trans ?_
    (P.words_rel (fun i t => x i t + w i) S i ω t u).symm)
  simp only [add_comm _ (w i),Model.move_add]
  rfl

theorem words_sum_slice (x : ∀ i, U.I i → M.X) (y : ∀ i, V.I i → M.X)
    (S : Finset Sensor) (j : ∀ i, V.I i) :
    (P.words (U := U.prod V) (fun i t => x i t.1 + y i t.2) S).slice j =
      P.shift (fun i => y i (j i)) (P.words x S) := by
  rw [P.shift_words]
  apply Label.ext
  intro i ω t u
  exact (P.words_rel (U := U.prod V) (fun i t => x i t.1 + y i t.2)
    S i ω (t,j i) (u,j i)).trans (P.words_rel (U := U)
      (fun i t => x i t + y i (j i)) S i ω t u).symm

theorem words_sum {x : ∀ i, U.I i → M.X} {y : ∀ i, V.I i → M.X} (hy : Tiny y)
    (S : Finset Sensor) (L : Label U) (hl : ∀ w, P.shift w L = L) :
    (P.words (U := U.prod V) (fun i t => x i t.1 + y i t.2) S).h
      (L.prod (⊥ : Label V)) = (P.words x S).h L := by
  rw [← Label.left_right]
  apply Label.h_slice
  intro j
  rw [P.words_sum_slice]
  have he : (L.left V).slice j = L :=
    Label.ext (fun _ _ _ _ => ⟨And.left,fun h => ⟨h,trivial⟩⟩)
  rw [he]
  simpa only [hl] using P.shift_h (hy.choose j) (P.words x S) L

end Setting
end ThreeSensors.Asymp
