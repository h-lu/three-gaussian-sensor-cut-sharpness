module

public import Solution.RationalShift
public import Solution.ExactWeights

/-! Reduction of a convex conclusion to rational witnesses. Induct on
the dimension of the rational span of 1 and the eight weights. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors.FieldCode

theorem shift_into {V : Submodule ℚ ℝ} {x : ℝ} (h1 : (1 : ℝ) ∈ V) (hx : x ∈ V)
    {p : ℝ →ₗ[ℚ] ℚ} (hp : p 1 = 0) (he : p x = 1) (q : ℚ)
    {y : ℝ} (hy : y ∈ V) : shift p (q-x) y ∈ V ⊓ p.ker := by
  have hq : (q : ℝ) = q • (1 : ℝ) := by simp [Rat.smul_def]
  change y + p y • ((q : ℝ)-x) ∈ _
  rw [hq]
  refine ⟨V.add_mem hy (V.smul_mem _ (V.sub_mem (V.smul_mem _ h1) hx)),?_⟩
  apply LinearMap.mem_ker.mpr
  rw [map_add,map_smul,map_sub,map_smul,hp,he]
  simp

theorem shift_combo {C : Set Triple} (hc : Convex ℝ C)
    (a : Triple) (p : ℝ →ₗ[ℚ] ℚ) {x : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, ∀ q : ℚ, t = q-x → shift p t ∘ a ∈ C) : a ∈ C := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (sub_lt_self x hε)
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn (lt_add_of_pos_right x hε)
  have h1 := h (y := (u : ℝ)-x) (by rw [Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith)
    u rfl
  have h2 := h (y := (v : ℝ)-x) (by rw [Real.dist_eq,sub_zero,abs_lt]; constructor <;> linarith)
    v rfl
  have hd : (0 : ℝ) < v-u := by linarith
  let r := ((v : ℝ)-x)/(v-u)
  let s := (x-(u : ℝ))/(v-u)
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hv.le) hd.le
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hu'.le) hd.le
  have he : r+s=1 := by unfold r s; rw [← add_div]; exact (div_eq_one_iff_eq hd.ne').mpr (by ring)
  have ht := hc h1 h2 hr hs he
  convert ht using 1
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,shift_apply,r,s]
  field_simp
  ring

variable {M : Model} {C : Set Triple}

theorem program_induction (hc : Convex ℝ C)
    (hr : ∀ a z s, 0 ≤ a → M.Admissible z s → M.Demand a z s →
      (∀ S, RatVal (z S)) → RatVal s → a ∈ C)
    (V : Submodule ℚ ℝ) [FiniteDimensional ℚ V] (h1 : (1 : ℝ) ∈ V) (a : Triple)
    (z : Block → ℝ) (s : ℝ) (ha : 0 ≤ a) (h : M.Admissible z s) (hd : M.Demand a z s)
    (hz : ∀ S, z S ∈ V) (hs : s ∈ V) : a ∈ C := by
  induction hn : finrank ℚ V using Nat.strong_induction_on generalizing V a z s with
  | ind n ih =>
    by_cases he : V ≤ Submodule.span ℚ {(1 : ℝ)}
    · have rat (x : ℝ) (hx : x ∈ V) : RatVal x := by
        obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (he hx)
        exact ⟨r,by simpa [Rat.smul_def] using hr⟩
      exact hr _ _ _ ha h hd (fun S => rat _ (hz S)) (rat _ hs)
    obtain ⟨x,hx,hne⟩ := Set.not_subset.mp he
    obtain ⟨p,hp,he⟩ := dual_point hne
    have hlt : V ⊓ p.ker < V := lt_of_le_not_ge inf_le_left (fun hh => by
      have hn' := LinearMap.mem_ker.mp (hh hx).2
      exact one_ne_zero (he.symm.trans hn'))
    have hW : FiniteDimensional ℚ ↥(V ⊓ p.ker) := Submodule.finiteDimensional_of_le inf_le_left
    apply shift_combo hc a p (x := x)
    filter_upwards [shift_pi p ha,shift_admissible p hp h,shift_demand p hp hd]
      with t ha' h' hd'
    rintro q rfl
    have ht := @shift_into V x h1 hx p hp he q
    exact ih _ ((Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hn) (V ⊓ p.ker)
      ⟨h1,LinearMap.mem_ker.mpr hp⟩ _ _ _ ha' h' hd' (fun S => ht (hz S)) (ht hs) rfl

theorem convex_of_rational (hc : Convex ℝ C)
    (hr : ∀ a z s, 0 ≤ a → M.Admissible z s → M.Demand a z s →
      (∀ S, RatVal (z S)) → RatVal s → a ∈ C) : M.program ⊆ C := by
  intro a ha
  obtain ⟨ha,z,s,h,hd⟩ := Model.mem_program_iff.mp ha
  let S := insert (1 : ℝ) (insert s (Set.range z))
  have hS : S.Finite := ((Set.finite_range _).insert _).insert _
  have := FiniteDimensional.span_of_finite ℚ hS
  exact program_induction hc hr (Submodule.span ℚ S) (Submodule.subset_span (by simp [S]))
    a z s ha h hd (fun i => Submodule.subset_span (by simp [S])) (Submodule.subset_span (by simp [S]))

end ThreeSensors.FieldCode
