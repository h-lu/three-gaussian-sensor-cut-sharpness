module

public import Solution.Cross

/-! The crossing count can be integrated before applying a second-moment
bound. This permits dimension two without a logarithmic loss. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
namespace ThreeSensors.Model

variable {M : Model} {d n : ℕ} {b h K ε : ℝ} {c : M.Policy}

def closeLoss (c : M.Policy) (K : ℝ) (x : Coords d) (ω : M.Trial) : ℝ :=
  if ‖x‖ ≤ K * M.error c ω then 1 else 0

theorem closeLoss_nonneg (c : M.Policy) (K : ℝ) (x : Coords d) (ω : M.Trial) :
    0 ≤ closeLoss c K x ω := by unfold closeLoss; split <;> norm_num

theorem closeLoss_int [IsProbabilityMeasure M.μ] (c : M.Policy) (K : ℝ) (x : Coords d) :
    Integrable (closeLoss c K x) M.law := by
  have hm : Measurable (closeLoss c K x) :=
    Measurable.ite (measurableSet_le measurable_const
      (measurable_const.mul (M.measurable_error c))) measurable_const measurable_const
  exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun ω => by
    unfold closeLoss
    split <;> norm_num)

def neighbors (c : M.Policy) (K h : ℝ) (x : Mesh d n) (y : Mesh d n → M.X) (ω : M.Trial) :=
  ∑ z ∈ Finset.univ.erase x, closeLoss c K (Mesh.point h z - Mesh.point h x) (M.move (y z) ω)

theorem neighbors_nonneg (c : M.Policy) (K h : ℝ) (x : Mesh d n) (y : Mesh d n → M.X)
    (ω : M.Trial) : 0 ≤ neighbors c K h x y ω :=
  Finset.sum_nonneg fun _ _ => closeLoss_nonneg _ _ _ _

theorem neighbors_ge {x z : Mesh d n} {y : Mesh d n → M.X} {ω : M.Trial}
    (hz : z ≠ x) (he : ‖Mesh.point h z - Mesh.point h x‖ ≤ K * M.error c (M.move (y z) ω)) :
    1 ≤ neighbors c K h x y ω := by
  have ht := Finset.single_le_sum (s := Finset.univ.erase x)
    (f := fun z => closeLoss c K (Mesh.point h z - Mesh.point h x) (M.move (y z) ω))
    (fun z _ => closeLoss_nonneg _ _ _ _) (Finset.mem_erase.mpr ⟨hz,Finset.mem_univ _⟩)
  exact (ite_eq_left he).symm.trans_le ht

theorem Centers.neighbors_bound (P : M.Centers ε) [IsProbabilityMeasure M.μ]
    (hh : 0 < h) (hK : 0 < K) (hspace : K * (2:ℝ)^(-b) < h)
    (hm : M.MSE b c) (hd : d ≤ 2 ∨ M.AlmostSure b c) (x : Mesh d n)
    {y : Mesh d n → M.X} (hy : ∀ z, ‖y z‖ ≤ P.δ) :
    Integrable (neighbors c K h x y) P.ρ ∧
    (∫ ω, neighbors c K h x y ω ∂P.ρ) ≤ 9 * (K/h)^2 * (2:ℝ)^(-2*b) := by
  let S := Finset.univ.erase x
  let f (z : Mesh d n) := closeLoss c K (Mesh.point h z - Mesh.point h x)
  have hfi z : Integrable (f z) M.law := closeLoss_int _ _ _
  have hfm z := P.integral_move (hy z) (hfi z) (closeLoss_nonneg _ _ _)
  refine ⟨integrable_finsetSum _ (fun z _ => (hfm z).1),?_⟩
  unfold neighbors
  rw [integral_finsetSum _ (fun z _ => (hfm z).1)]
  apply (Finset.sum_le_sum (s := S) (fun z _ => (hfm z).2)).trans
  rw [← integral_finsetSum S (fun z _ => hfi z)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm.2 (by positivity : 0 ≤ 9 * (K/h)^2))
  rw [← integral_const_mul]
  apply integral_mono_ae (integrable_finsetSum S (fun z _ => hfi z)) (hm.1.const_mul _)
  have hc ω : ∑ z ∈ S, f z ω = (Mesh.near x h (K * M.error c ω)).card := by
    unfold f closeLoss
    rw [Finset.sum_boole]
    rfl
  rcases hd with hd|hd
  · refine .of_forall fun ω => ?_
    dsimp only
    rw [hc]
    exact (Mesh.card_near_two hh _ hd).trans_eq (by ring)
  · filter_upwards [hd] with ω hω
    rw [hc,Mesh.near_empty hh x ((mul_le_mul_of_nonneg_left hω hK.le).trans_lt hspace),
      Finset.card_empty,Nat.cast_zero]
    positivity

end ThreeSensors.Model
