module

public import Solution.Separation

/-! Finite selection by the union bound. All parameters can be chosen on a
finite grid. Fixing the nonpivot coordinates determines at most one bad point. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Separation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I W : Type} [Fintype I] {N : ℕ} {D : Set E} {K H R : ℝ}

def rank (v : I → E) := finrank ℝ (Submodule.span ℝ (Set.range v))

open Classical in
def bad (N : ℕ) (R H : ℝ) (v : I → E) : Finset (I → Fin N) :=
  Finset.univ.filter fun x => ‖value H v x‖ ≤ R

theorem mem_bad (x : I → Fin N) (v : I → E) :
    x ∈ bad N R H v ↔ ‖value H v x‖ ≤ R := by simp [bad]

theorem bad_count (hK : DualBound D K) (hR : 0 ≤ R) (hH : 2 * K * R < H)
    (N : ℕ) {v : I → E} (hv : ∀ i, v i ∈ D) :
    (bad N R H v).card * N^(rank v) ≤ N^(Fintype.card I) := by
  classical
  obtain ⟨J,e,he,hs,hl⟩ := exists_linearIndependent' ℝ v
  let := Fintype.ofInjective e he
  let S := Set.range e
  let f : bad N R H v → ((Sᶜ : Set I) → Fin N) := fun x i => x.val i.val
  have hi : Function.Injective f := fun x y h => Subtype.ext (hK.unique hH hR hv hl
    ((mem_bad _ _).mp x.property) ((mem_bad _ _).mp y.property)
    (fun i hi => congrFun h (⟨i,hi⟩ : (Sᶜ : Set I))))
  have hcard := Fintype.card_le_of_injective f hi
  have hrank : rank v = Fintype.card J := by rw [rank,← hs,finrank_span_eq_card hl]
  have hle := Fintype.card_le_of_injective e he
  rw [Fintype.card_coe,Fintype.card_fun,Fintype.card_fin,Fintype.card_compl_set,
    show Fintype.card S = Fintype.card J from Set.card_range_of_injective he] at hcard
  rw [hrank]
  exact (Nat.mul_le_mul_right _ hcard).trans_eq (by rw [← pow_add,Nat.sub_add_cancel hle])

theorem select (hK : DualBound D K) (hR : 0 ≤ R) (hH : 2 * K * R < H)
    (hN : 0 < N) {s : Finset W} {v : W → I → E} (hv : ∀ w ∈ s, ∀ i, v w i ∈ D)
    (ht : ∑ w ∈ s, 1 / (N : ℝ)^(rank (v w)) < 1) :
    ∃ t : I → ℝ, (∀ i, |t i| ≤ H * N) ∧ ∀ w ∈ s, R < ‖∑ i, t i • v w i‖ := by
  classical
  let B w := bad N R H (v w)
  have hc : (s.biUnion B).card < (Finset.univ : Finset (I → Fin N)).card := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    apply lt_of_le_of_lt Finset.card_biUnion_le
    have he (w) (hw : w ∈ s) :
        ((B w).card : ℝ) ≤ 1 / (N : ℝ)^(rank (v w)) * (N : ℝ)^(Fintype.card I) := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
      exact_mod_cast bad_count hK hR hH N (hv w hw)
    have hle := Finset.sum_le_sum he
    rw [← Finset.sum_mul] at hle
    have hh := hle.trans_lt (mul_lt_of_lt_one_left (by positivity) ht)
    exact_mod_cast hh
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨fun i => H * (x i).val,fun i => ?_,fun w hw => ?_⟩
  · have hp := hK.pos
    have hH' : 0 ≤ H := (by positivity : 0 ≤ 2*K*R).trans hH.le
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (x i).isLt.le) hH'
  · exact lt_of_not_ge (fun h => hx (Finset.mem_biUnion.mpr ⟨w,hw,(mem_bad _ _).mpr h⟩))

variable [FiniteDimensional ℝ E]

/-- A single sampling radius constant works for all finite families of tests
built from this finite column set. -/
theorem finite_selection (hD : D.Finite) (hR : 0 ≤ R) :
    ∃ H : ℝ, 0 < H ∧ ∀ {I W : Type} [Fintype I] {N : ℕ}, 0 < N →
      ∀ {s : Finset W} {v : W → I → E}, (∀ w ∈ s, ∀ i, v w i ∈ D) →
      (∑ w ∈ s, 1 / (N : ℝ)^(rank (v w)) < 1) →
      ∃ t : I → ℝ, (∀ i, |t i| ≤ H * N) ∧ ∀ w ∈ s, R < ‖∑ i, t i • v w i‖ := by
  obtain ⟨K,hK⟩ := dual_bound hD
  have hp := hK.pos
  exact ⟨2*K*R+1,by positivity,@fun _ _ _ _ hn _ _ hv ht =>
    select hK hR (lt_add_one _) hn hv ht⟩

end ThreeSensors.Separation
