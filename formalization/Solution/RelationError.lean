module

public import Solution.FieldError
public import Solution.Exact

/-! Control of the error after any fixed linear relation or target row.
The comparison with real coordinates follows from all field projections. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable {K : FieldOfData} {M : Model}

def observe (p : ℝ →ₗ[K] K) (r : Readings M.m) : Data M K :=
  fun i => extract p _ (r i)

def Matches (g : Data M K →ₗ[K] K) (r : Readings M.m) (v : ℝ) : Prop :=
  ∀ p : ℝ →ₗ[K] K, g (observe p r) = p v

def coeff (g : Data M K →ₗ[K] K) (i : Sensor) (j : Fin (M.m i)) : K :=
  g (Pi.single i (Pi.single j 1))

theorem eval_coeff (g : Data M K →ₗ[K] K) (w : Data M K) :
    g w = ∑ i, ∑ j, coeff g i j * w i j := by
  have he : w = ∑ i, ∑ j, w i j • (Pi.single i (Pi.single j 1) : Data M K) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    apply Finset.sum_congr rfl
    intro i _
    let f := LinearMap.single K (fun i => Fin (M.m i) → K) i
    change f (w i) = _
    conv_lhs => rw [← Finset.univ_sum_single (w i),map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Pi.single_smul,← Pi.single_smul,smul_eq_mul,mul_one]
    rfl
  conv_lhs => rw [he]
  simp only [map_sum,map_smul,smul_eq_mul,coeff,mul_comm]

theorem Matches.real {g : Data M K →ₗ[K] K} {r : Readings M.m} {v : ℝ} (h : Matches g r v) :
    v = ∑ i, ∑ j, (coeff g i j : ℝ) * r i j := by
  let y := ∑ i, ∑ j, (coeff g i j : ℝ) * r i j
  have he (p : ℝ →ₗ[K] K) : p v = p y := by
    rw [← h p,eval_coeff]
    unfold y
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact (map_smul p (coeff g i j) (r i j)).symm
  obtain ⟨d,c,p,hp⟩ := expansion K (fun b : Bool => if b then v else y)
  have hh := hp true
  simpa only [ite_true,he] using (hh.symm.trans (by simpa [he] using hp false : _ = y))

variable [FiniteDimensional ℚ K]

def Near (w : Data M K) (r : Readings M.m) : Prop := ∀ i j, Close (w i j) (r i j)

def allowance (g : Data M K →ₗ[K] K) (c : K) : ℝ :=
  ∑ i, ∑ j, weight (c * coeff g i j)

theorem relation_error {g : Data M K →ₗ[K] K} {r : Readings M.m} {v : ℝ}
    {w : Data M K} (hm : Matches g r v) (hw : Near w r) (c : K) :
    |defect (g w) v c| ≤ allowance g c := by
  have he : defect (g w) v c =
      ∑ i, ∑ j, defect (w i j) (r i j) (c * coeff g i j) := by
    rw [hm.real,eval_coeff]
    simp only [defect_apply,Finset.mul_sum,map_sum,Rat.cast_sum,Finset.sum_sub_distrib,
      IntermediateField.coe_mul,mul_assoc]
  rw [he]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
    close_bound (hw i j) _)

end ThreeSensors.FieldCode
