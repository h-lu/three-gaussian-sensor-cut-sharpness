module

public import Solution.FieldMatrix
public import Solution.QuotientReport

/-! Per-sensor copies, ranks over the rationals and quotient reports. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

abbrev Samples (M : Model) (K : FieldOfData) (l : ℕ) (i : Sensor) :=
  Fin l → Fin (M.m i) → K

def many (M : Model) (K : FieldOfData) (l : ℕ) (i : Sensor) :
    Samples M K l i →ₗ[ℚ] (Fin l → M.EquationSpace) :=
  LinearMap.piMap fun _ => (input M K i).restrictScalars ℚ

variable {K : FieldOfData} {M : Model} {N : Counts} {l k : ℕ} {a : Triple}

theorem many_range {i : Sensor} {x : Fin l → M.EquationSpace} :
    x ∈ (many M K l i).range ↔ ∀ j, x j ∈ space M K i := by
  refine ⟨?_,fun h => ?_⟩
  · rintro ⟨z,rfl⟩ j
    exact ⟨z j,rfl⟩
  · choose z hz using h
    exact ⟨z,funext hz⟩

theorem Defined.many_dim [FiniteDimensional ℚ K] (h : Defined M K) (l : ℕ) (i : Sensor) :
    finrank ℚ (many M K l i).range ≤ l * finrank ℚ K * finrank ℝ (M.U i) := by
  have hf : FiniteDimensional ℚ (space M K i) := Module.Finite.trans K _
  let f : Samples M K l i →ₗ[ℚ] (Fin l → space M K i) :=
    LinearMap.piMap fun _ => (input M K i).rangeRestrict.restrictScalars ℚ
  let g : (Fin l → space M K i) →ₗ[ℚ] (Fin l → M.EquationSpace) :=
    LinearMap.piMap fun _ => (space M K i).subtype.restrictScalars ℚ
  have he : many M K l i = g.comp f := rfl
  rw [he]
  refine (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans
    (g.finrank_range_le.trans ?_)
  rw [finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
  rw [mul_assoc,← finrank_mul_finrank ℚ K]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (h.dim_space i))

theorem Allocation.report [FiniteDimensional ℚ K] (ha : Allocation M K l N a)
    (h : Defined M K) (T : (Fin k → N.Dom) →ₗ[ℚ] (Fin (k*l) → M.EquationSpace))
    (hi : Function.Injective T) (i : Sensor)
    (hl : ∀ x ∈ Blowup.power (N.localPart i) k, ∀ m, T x m ∈ space M K i) :
    ∃ (s : ℕ) (e : Samples M K (k*l) i →ₗ[ℚ] (Fin s → ℚ)),
      (s : ℝ) ≤ (k*l : ℕ) * (finrank ℚ K : ℝ) * a i ∧
      ∀ x, e x = 0 → many M K (k*l) i x ∈ T.range := by
  have hh : (Blowup.power (N.localPart i) k).map T ≤ (many M K (k*l) i).range := by
    rintro _ ⟨x,hx,rfl⟩
    exact many_range.mpr (hl x hx)
  obtain ⟨s,e,he,hm⟩ := quotient_report _ _ _ hi hh
  refine ⟨s,e,?_,hm⟩
  rw [Blowup.dim_power] at he
  have hle := he.trans_le (h.many_dim _ i)
  have hc : (s : ℝ) + k * (finrank ℚ (N.localPart i) : ℝ) ≤
      k * (l : ℝ) * finrank ℚ K * finrank ℝ (M.U i) := by exact_mod_cast hle
  rw [Nat.cast_mul]
  linarith only [hc,mul_le_mul_of_nonneg_left (ha i) (Nat.cast_nonneg (α := ℝ) k)]

end ThreeSensors.FieldCode
