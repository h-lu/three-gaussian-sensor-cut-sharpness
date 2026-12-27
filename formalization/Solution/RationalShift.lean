module

public import Solution.ClosedProgram

/-! A simultaneous rational-linear perturbation preserves equalities
exactly, and preserves a finite set of weak inequalities near zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors.FieldCode

def shift (p : ℝ →ₗ[ℚ] ℚ) (t : ℝ) : ℝ →ₗ[ℚ] ℝ :=
  LinearMap.id + (LinearMap.toSpanSingleton ℚ ℝ t).comp p

theorem shift_apply (p : ℝ →ₗ[ℚ] ℚ) (t x : ℝ) :
    shift p t x = x + p x * t := by simp [shift,Rat.smul_def]

theorem dual_point {x : ℝ} (hx : x ∉ Submodule.span ℚ {(1 : ℝ)}) :
    ∃ p : ℝ →ₗ[ℚ] ℚ, p 1 = 0 ∧ p x = 1 := by
  let V := Submodule.span ℚ {(1 : ℝ)}
  have hn : V.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero _).mp hx
  obtain ⟨g,hg⟩ := (LinearMap.toSpanSingleton ℚ _ (V.mkQ x)).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton ℚ hn)
  refine ⟨g.comp V.mkQ,?_,?_⟩
  · have he : V.mkQ 1 = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)
    rw [LinearMap.comp_apply,he,map_zero]
  · simpa using DFunLike.congr_fun hg (1 : ℚ)

variable (p : ℝ →ₗ[ℚ] ℚ) {a : Triple} {z : Block → ℝ} {s : ℝ} {M : Model}

theorem shift_le {x y : ℝ} (h : x ≤ y) :
    ∀ᶠ t : ℝ in 𝓝 0, shift p t x ≤ shift p t y := by
  rcases h.eq_or_lt with rfl|h
  · exact .of_forall fun _ => le_rfl
  have ht (x : ℝ) : Tendsto (fun t => shift p t x) (𝓝 0) (𝓝 x) := by
    simp only [shift_apply]
    simpa using! (continuousAt_const (x := (0 : ℝ)) (y := x)).add
      (continuousAt_const (y := (p x : ℝ)) |>.mul continuousAt_id)
      |>.tendsto
  exact ((ht x).eventually_lt (ht y) h).mono fun _ ht => ht.le

theorem shift_nonneg {x : ℝ} (h : 0 ≤ x) : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ shift p t x := by
  simpa using shift_le p h

theorem shift_pi {I : Type} [Finite I] {x : I → ℝ} (h : 0 ≤ x) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ shift p t ∘ x :=
  eventually_all.mpr fun i => shift_nonneg p (h i)

theorem shift_nat (hp : p 1 = 0) (t : ℝ) (n : ℕ) : shift p t n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,map_add,ih,shift_apply,hp]
    simp

theorem shift_mul (t : ℝ) (n : ℕ) (x : ℝ) :
    shift p t (n * x) = n * shift p t x := by
  rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]

theorem shift_admissible (hp : p 1 = 0) (h : M.Admissible z s) :
    ∀ᶠ t : ℝ in 𝓝 0, M.Admissible (shift p t ∘ z) (shift p t s) := by
  simp only [M.admissible_test,eventually_and,eventually_all]
  refine ⟨shift_pi p h.ordinary,shift_nonneg p h.star,fun J k => ?_⟩
  filter_upwards [shift_le p (h.rank J (M.testPlane J k))] with t ht
  rwa [map_add,shift_mul,map_sum,shift_nat p hp] at ht

theorem shift_demand (hp : p 1 = 0) (h : M.Demand a z s) :
    ∀ᶠ t : ℝ in 𝓝 0, M.Demand (shift p t ∘ a) (shift p t ∘ z) (shift p t s) := by
  apply eventually_all.mpr
  intro i
  filter_upwards [shift_le p (h i)] with t ht
  simpa only [incident,map_sub,shift_nat p hp,map_add,map_sum,apply_ite,Function.comp_apply,
    map_zero] using ht

end ThreeSensors.FieldCode
