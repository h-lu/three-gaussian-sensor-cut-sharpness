module

public import Solution.NeighborLoss
public import Solution.Packing

/-! The loss in the packing test is the sum of the squared error on the
diagonal and two counts on the crossed samples. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
namespace ThreeSensors.Model.Cross.Chart

variable {M : Model} {d n : ℕ} {X : M.Cross d} (C : X.Chart) {b h ε : ℝ} {c : M.Policy}

def loss (c : M.Policy) (h : ℝ) (a : Index M d n) (ω : M.Trial) : ℝ :=
  (2 * C.K / h)^2 * M.error c (M.move (C.draw h a) ω)^2 +
    neighbors c C.K h a.2 (fun z => C.sample h a.1 z a.2) ω +
    neighbors c C.K h a.2 (fun z => C.sample h a.1 a.2 z) ω

theorem loss_nonneg (c : M.Policy) (h : ℝ) (a : Index M d n) (ω : M.Trial) :
    0 ≤ C.loss c h a ω :=
  add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (neighbors_nonneg _ _ _ _ _ _))
    (neighbors_nonneg _ _ _ _ _ _)

theorem good {a : Index M d n} {ω : M.Trial} (hh : 0 < h) (ha : C.loss c h a ω < 1) :
    2 * C.K * M.error c (M.move (C.draw h a) ω) < h ∧
    neighbors c C.K h a.2 (fun z => C.sample h a.1 z a.2) ω < 1 ∧
    neighbors c C.K h a.2 (fun z => C.sample h a.1 a.2 z) ω < 1 := by
  have h₁ := neighbors_nonneg c C.K h a.2 (fun z => C.sample h a.1 z a.2) ω
  have h₂ := neighbors_nonneg c C.K h a.2 (fun z => C.sample h a.1 a.2 z) ω
  have h₃ := mul_nonneg (sq_nonneg (2 * C.K / h)) (sq_nonneg (M.error c (M.move (C.draw h a) ω)))
  unfold loss at ha
  refine ⟨?_,by linarith,by linarith⟩
  have ht : ((2 * C.K / h) * M.error c (M.move (C.draw h a) ω))^2 < 1 := by
    rw [mul_pow]
    linarith
  rw [div_mul_eq_mul_div] at ht
  have : 2 * C.K * M.error c (M.move (C.draw h a) ω) / h < 1 := by nlinarith
  exact (div_lt_one hh).mp this

theorem loss_inj (hh : 0 < h) (ω : M.Trial) (a b : Index M d n) (ha : C.loss c h a ω < 1)
    (hb : C.loss c h b ω < 1)
    (he : M.messages c (M.move (C.draw h a) ω) = M.messages c (M.move (C.draw h b) ω)) :
    a = b := by
  obtain ⟨ha,h₁,h₂⟩ := C.good hh ha
  have hv := C.separated hh a b he ha (C.good hh hb).1
  apply Prod.ext hv
  by_contra hne
  let Δ := Mesh.point h b.2 - Mesh.point h a.2
  have hx := X.large_error (C.cross_words h a b hv he)
  have hu : M.move (X.u Δ) (M.move (C.draw h a) ω) = M.move (C.sample h a.1 b.2 a.2) ω := by
    rw [← Function.comp_apply (f := M.move _) (g := M.move _),← move_add]
    simp only [Δ,draw,sample,map_sub]
    congr 1
    abel
  have hw : M.move (X.w Δ) (M.move (C.draw h a) ω) = M.move (C.sample h a.1 a.2 b.2) ω := by
    rw [← Function.comp_apply (f := M.move _) (g := M.move _),← move_add]
    simp only [Δ,draw,sample,map_sub]
    congr 1
    abel
  rw [hu,hw] at hx
  rcases hx with hx|hx
  · exact h₁.not_ge (neighbors_ge (Ne.symm hne) ((C.lu Δ).trans (mul_le_mul_of_nonneg_left hx C.pos.le)))
  · exact h₂.not_ge (neighbors_ge (Ne.symm hne) ((C.lu Δ).trans (mul_le_mul_of_nonneg_left hx C.pos.le)))

theorem loss_bound [IsProbabilityMeasure M.μ] (P : M.Centers ε)
    (hh : 0 < h) (hspace : C.K * (2:ℝ)^(-b) < h) (hr : 3 * C.K * (h*n) ≤ P.δ)
    (hm : M.MSE b c) (hd : d ≤ 2 ∨ M.AlmostSure b c) (a : Index M d n) :
    Integrable (C.loss c h a) P.ρ ∧
    (∫ ω, C.loss c h a ω ∂P.ρ) ≤ 22 * (C.K/h)^2 * (2:ℝ)^(-2*b) := by
  have hy (t u : Mesh d n) := (C.bound hh a.1 t u).trans hr
  have h₁ := P.neighbors_bound hh C.pos hspace hm hd a.2
    (y := fun z => C.sample h a.1 z a.2) (fun z => hy z _)
  have h₂ := P.neighbors_bound hh C.pos hspace hm hd a.2
    (y := fun z => C.sample h a.1 a.2 z) (fun z => hy _ z)
  have h₀ := P.mse_move (show ‖C.draw h a‖ ≤ P.δ from hy _ _) hm
  have hi := h₀.1.const_mul ((2 * C.K / h)^2)
  refine ⟨(hi.add h₁.1).add h₂.1,?_⟩
  unfold loss
  have hi' : Integrable (fun ω => (2 * C.K / h)^2 * M.error c (M.move (C.draw h a) ω)^2 +
      neighbors c C.K h a.2 (fun z => C.sample h a.1 z a.2) ω) P.ρ := hi.add h₁.1
  rw [integral_add hi' h₂.1, integral_add hi h₁.1,integral_const_mul]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀.2 (sq_nonneg _)) h₁.2)
    h₂.2).trans_eq (by ring)

theorem mesh_bound [IsProbabilityMeasure M.μ] (P : M.Centers ε)
    (hn : 0 < n) (hh : 0 < h) (hspace : C.K * (2:ℝ)^(-b) < h) (hr : 3 * C.K * (h*n) ≤ P.δ)
    (hε : 22 * (C.K/h)^2 * (2:ℝ)^(-2*b) ≤ ε)
    (hf : M.FiniteLengths c) (hm : M.MSE b c) (hd : d ≤ 2 ∨ M.AlmostSure b c) :
    (1 - 2 * ε) * ((M.s : ℝ) + d) * log n ≤ log 2 * (∑ i, M.lengths c i) + 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  have hl a := C.loss_bound P hh hspace hr hm hd a
  have he := P.packing_bound hf (I := Index M d n) (y := C.draw h)
    (fun a => (C.bound hh a.1 a.2 a.2).trans hr) (C.loss_nonneg _ _)
    (fun a => ⟨(hl a).1,(hl a).2.trans hε⟩) (C.loss_inj hh)
  rw [Fintype.card_prod,card_mesh,card_mesh,← pow_add,Nat.cast_pow,Real.log_pow,
    Nat.cast_add,← mul_assoc] at he
  exact he

end ThreeSensors.Model.Cross.Chart
