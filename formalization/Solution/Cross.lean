module

public import Solution.LinearBounds
public import Solution.Perturb

/-! A pair of supported variations which can be crossed sensor by sensor. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model

structure Cross (M : Model) (d : ℕ) where
  u : Coords d →ₗ[ℝ] M.X
  w : Coords d →ₗ[ℝ] M.X
  cancel : ∀ t, M.F (u t) + M.F (w t) = 0
  inj : Function.Injective (M.F.comp u)
  split : ∀ i, (∀ t, M.reading i (u t) = 0) ∨ (∀ t, M.reading i (w t) = 0) ∨
    (∀ t, M.reading i (u t) = M.reading i (w t))

variable {M : Model} {d : ℕ} {c : M.Policy} {ω : M.Trial} {y z : M.X}

theorem same_words_bound
    (he : M.messages c (M.move y ω) = M.messages c (M.move z ω)) :
    ‖M.F y - M.F z‖ ≤ M.error c (M.move y ω) + M.error c (M.move z ω) := by
  unfold error
  rw [he]
  have ht : M.F y - M.F z = (c.decode (M.messages c (M.move z ω),ω.2.2) - M.F (M.move z ω).1) -
      (c.decode (M.messages c (M.move z ω),ω.2.2) - M.F (M.move y ω).1) := by
    simp only [move,map_add]
    abel
  rw [ht,add_comm]
  exact norm_sub_le _ _

theorem same_local (i : Sensor) (h : M.reading i y = M.reading i z) :
    M.messages c (M.move y ω) i = M.messages c (M.move z ω) i := by
  simp only [messages,move,map_add,h]

namespace Cross
variable (X : M.Cross d) {t : Coords d}

theorem words (he : M.messages c ω = M.messages c (M.move (X.u t + X.w t) ω)) :
    M.messages c (M.move (X.u t) ω) = M.messages c (M.move (X.w t) ω) := by
  funext i
  have h := congrFun he i
  have hz : M.messages c (M.move 0 ω) i = M.messages c ω i := by simp
  rcases X.split i with hu|hw|hu
  · exact (same_local i (hu t)).trans ((hz.trans h).trans
      (same_local i (by rw [map_add,hu t,zero_add])))
  · exact (same_local i (by rw [map_add,hw t,add_zero])).trans
      ((hz.trans h).symm.trans (same_local i (hw t).symm))
  · exact same_local i (hu t)

theorem large_error (he : M.messages c ω = M.messages c (M.move (X.u t + X.w t) ω)) :
    ‖M.F (X.u t)‖ ≤ M.error c (M.move (X.u t) ω) ∨
    ‖M.F (X.u t)‖ ≤ M.error c (M.move (X.w t) ω) := by
  have h := same_words_bound (X.words he)
  have h' : M.F (X.w t) = - M.F (X.u t) := eq_neg_of_add_eq_zero_left
    (by rw [add_comm]; exact X.cancel t)
  rw [h',sub_neg_eq_add,← two_smul ℝ,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  by_contra! hlt
  linarith

/-- A parametrization of one complementary grid in target coordinates.
The constant K simultaneously controls separation and the size of shifts. -/
structure Chart (X : M.Cross d) where
  j : Coords M.s →ₗ[ℝ] M.X
  K : ℝ
  pos : 0 < K
  uj : ∀ x, ‖j x‖ ≤ K * ‖x‖
  uu : ∀ x, ‖X.u x‖ ≤ K * ‖x‖
  uw : ∀ x, ‖X.w x‖ ≤ K * ‖x‖
  lj : ∀ x, ‖x‖ ≤ K * ‖M.F (j x)‖
  lu : ∀ x, ‖x‖ ≤ K * ‖M.F (X.u x)‖

theorem chart (h : M.Valid) : Nonempty X.Chart := by
  have hj := section_linear M.F h.2.2.2.2.2
  rw [finrank_vec] at hj
  obtain ⟨j,hj⟩ := hj
  obtain ⟨a,ha,ha'⟩ := upper_linear j
  obtain ⟨b,hb,hb'⟩ := upper_linear X.u
  obtain ⟨c,hc,hc'⟩ := upper_linear X.w
  obtain ⟨e,he,he'⟩ := lower_linear _ hj
  obtain ⟨f,hf,hf'⟩ := lower_linear _ X.inj
  refine ⟨j,a+b+c+e+f,by positivity,fun x => (ha' x).trans ?_,fun x => (hb' x).trans ?_,
    fun x => (hc' x).trans ?_,fun x => (he' x).trans ?_,fun x => (hf' x).trans ?_⟩
  all_goals exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

namespace Chart
variable {X : M.Cross d} (C : X.Chart) {n : ℕ} {h : ℝ}

abbrev Index (M : Model) (d n : ℕ) := Mesh M.s n × Mesh d n

def sample (h : ℝ) (v : Mesh M.s n) (t u : Mesh d n) : M.X :=
  C.j (Mesh.point h v) + X.u (Mesh.point h t) + X.w (Mesh.point h u)

def draw (h : ℝ) (a : Index M d n) := C.sample h a.1 a.2 a.2

theorem bound (hh : 0 < h) (v : Mesh M.s n) (t u : Mesh d n) :
    ‖C.sample h v t u‖ ≤ 3 * C.K * (h * n) := by
  have hj := (C.uj _).trans (mul_le_mul_of_nonneg_left (Mesh.norm_point hh.le v) C.pos.le)
  have hu := (C.uu _).trans (mul_le_mul_of_nonneg_left (Mesh.norm_point hh.le t) C.pos.le)
  have hw := (C.uw _).trans (mul_le_mul_of_nonneg_left (Mesh.norm_point hh.le u) C.pos.le)
  exact (norm_add_le_of_le (norm_add_le_of_le hj hu) hw).trans_eq (by ring)

theorem target (h : ℝ) (a : Index M d n) :
    M.F (C.draw h a) = M.F (C.j (Mesh.point h a.1)) := by
  simp only [draw,sample,map_add,add_assoc,X.cancel,add_zero]

theorem separated (hh : 0 < h) (a b : Index M d n)
    (he : M.messages c (M.move (C.draw h a) ω) = M.messages c (M.move (C.draw h b) ω))
    (ha : 2 * C.K * M.error c (M.move (C.draw h a) ω) < h)
    (hb : 2 * C.K * M.error c (M.move (C.draw h b) ω) < h) : a.1 = b.1 := by
  by_contra hne
  have hl := (Mesh.spacing hh hne).trans (C.lj _)
  rw [map_sub,map_sub,← C.target h a,← C.target h b] at hl
  linarith [hl.trans (mul_le_mul_of_nonneg_left (same_words_bound he) C.pos.le)]

theorem cross_words (h : ℝ) (a b : Index M d n) (hv : a.1 = b.1)
    (he : M.messages c (M.move (C.draw h a) ω) = M.messages c (M.move (C.draw h b) ω)) :
    let Δ := Mesh.point h b.2 - Mesh.point h a.2
    M.messages c (M.move (C.draw h a) ω) =
      M.messages c (M.move (X.u Δ + X.w Δ) (M.move (C.draw h a) ω)) := by
  dsimp only
  rw [← Function.comp_apply (f := M.move _) (g := M.move _),← move_add,he]
  congr 2
  simp only [draw,sample,hv,map_sub]
  abel

end Chart
end Cross
end ThreeSensors.Model
