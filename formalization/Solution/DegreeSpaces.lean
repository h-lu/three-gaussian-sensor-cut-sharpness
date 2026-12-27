module

public import Solution.Graph

/-! Rational spans of real monomials in finitely many fixed coefficients.
Multiplication enlarges each degree by at most one. The dimension therefore
has arbitrarily small relative increments. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors.Degrees
variable (S : Finset ℝ) (k : ℕ)

def monomial (t : S → Fin (k+1)) : ℝ := ∏ i : S, (i.val : ℝ) ^ (t i).val

def space : Submodule ℚ ℝ := Submodule.span ℚ (Set.range (monomial S k))

instance : FiniteDimensional ℚ (space S k) :=
  FiniteDimensional.span_of_finite ℚ (Set.finite_range (monomial S k))

theorem one_mem : (1:ℝ) ∈ space S k :=
  Submodule.subset_span ⟨fun _ => 0, by simp [monomial]⟩

theorem positive : 0 < finrank ℚ (space S k) := by
  have : Nontrivial (space S k) :=
    ⟨⟨⟨1,one_mem S k⟩,0,fun he => one_ne_zero (congrArg Subtype.val he)⟩⟩
  exact finrank_pos

theorem upper : finrank ℚ (space S k) ≤ (k+1)^S.card := by
  have h := finrank_range_le_card (R := ℚ) (monomial S k)
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  exact h

theorem le_succ : space S k ≤ space S (k+1) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  exact Submodule.subset_span ⟨fun i => (t i).castSucc,by simp [monomial]⟩

theorem mul_mem (c : S) {x : ℝ} (hx : x ∈ space S k) : c.val * x ∈ space S (k+1) := by
  classical
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨t,rfl⟩ := h
    let a (i : S) := if i = c then 1 else (0 : ℕ)
    have h (i : S) : (t i).val + a i < k+1+1 := by
      unfold a
      split <;> omega
    refine Submodule.subset_span ⟨fun i => ⟨_,h i⟩,?_⟩
    simp only [monomial,pow_add,Finset.prod_mul_distrib]
    rw [mul_comm _ (∏ i : S, i.val ^ a i)]
    congr 1
    simp [a]
  | zero => rw [mul_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul a x _ h =>
    rw [show c.val * (a • x) = a • (c.val * x) by simp only [Rat.smul_def]; ring]
    exact Submodule.smul_mem _ _ h

theorem slow {r : ℝ} (hr : 1 < r) : ∃ k,
    (finrank ℚ (space S (k+1)) : ℝ) ≤ r * finrank ℚ (space S k) := by
  have hp := zero_lt_one.trans hr
  by_contra! h
  have hl (n : ℕ) : r^n ≤ (finrank ℚ (space S n) : ℝ) := by
    induction n with
    | zero => rw [pow_zero]; exact_mod_cast positive S 0
    | succ n ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih hp.le).trans (h n).le
  have ht := tendsto_pow_const_div_const_pow_of_one_lt S.card hr
  obtain ⟨n,hn,hu⟩ := ((eventually_ge_atTop 1).and
    (ht.eventually_lt_const (show 0 < 1/r by positivity))).exists
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have he := (div_lt_div_iff₀ (by positivity) hp).mp hu
  rw [one_mul,pow_succ] at he
  have hle := hl j |>.trans
    (Nat.cast_le (α := ℝ) |>.mpr (upper S j))
  rw [Nat.cast_pow] at hle
  exact (not_lt_of_ge hle) (lt_of_mul_lt_mul_right he hp.le)

end ThreeSensors.Degrees
