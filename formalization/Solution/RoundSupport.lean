module

public import Solution.Detect
public import Solution.SupportRows

/-! A fixed raw-coordinate modulus kills all relation errors of a
difference of rounded supported inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

variable {M : Model} {K : FieldOfData} [FiniteDimensional ℚ K]

def IntegralData (w : Data M K) : Prop := ∀ i j, Integral K (w i j)

theorem data_grid (M : Model) (K : FieldOfData) [FiniteDimensional ℚ K] :
    Grid (IntegralData (M := M) (K := K)) :=
  Grid.pi (V := fun i => Fin (M.m i) → K) (P := fun _ v => ∀ j, Integral K (v j))
    fun i => Grid.pi (V := fun _ : Fin (M.m i) => K) (P := fun _ => Integral K)
      fun _ => integral_grid K

def form (g : Data M K →ₗ[K] K) (i : Deg K) : Data M K →ₗ[ℚ] ℚ :=
  (pair K (basis K i)).comp (g.restrictScalars ℚ)

theorem form_eval (g : Data M K →ₗ[K] K) (i : Deg K) (w) :
    form g i w = dual K (g w) i := rfl

theorem Defined.rounded_support (h : Defined M K) :
    ∃ p : ℕ, 0 < p ∧ ∀ (x : M.X) (w : Data M K), Near w x.val →
      (∃ z, IntegralData z ∧ w = (p : ℚ) • z) → w ∈ domain M K := by
  let f (a : Row M K × Deg K) := form (checkRow M K a.1) a.2
  let B (a : Row M K × Deg K) := allowance (checkRow M K a.1) (basis K a.2)
  obtain ⟨C,hC,he⟩ := (data_grid M K).detect f B
  obtain ⟨p,hp⟩ := exists_nat_gt C
  have hp' : 0 < p := by exact_mod_cast hC.trans hp
  refine ⟨p,hp',?_⟩
  rintro x w hw ⟨z,hz,heq⟩
  apply mem_domain.mpr
  intro i
  apply (dual K).injective
  rw [map_zero]
  funext j
  have hb := relation_error (h.matches_check x i) hw (basis K j)
  rw [defect_apply,mul_zero,sub_zero] at hb
  have hf : f (i,j) w = p * f (i,j) z := by rw [heq,map_smul,smul_eq_mul]
  change f (i,j) w = 0
  rw [hf]
  apply he zero_lt_one (by rwa [mul_one]) _ _ hz
  rw [← hf,one_mul]
  exact hb

end ThreeSensors.FieldCode
