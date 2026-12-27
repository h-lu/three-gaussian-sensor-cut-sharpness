module

public import Solution.Kraft

/-! Averages over a finite uniform sample space. All entropy calculations
below use natural logarithms. A unit of b bits is b log 2 in these units. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace ThreeSensors.FD

variable {I J : Type} [Fintype I] [Fintype J]

def avg (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

theorem avg_congr {f g : I → ℝ} (he : ∀ i, f i = g i) : avg f = avg g :=
  congrArg avg (funext he)

theorem avg_mono {f g : I → ℝ} (he : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ => he i)) (Nat.cast_nonneg _)

theorem avg_nonneg {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (Finset.sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

@[simp] theorem avg_const [Nonempty I] (c : ℝ) : avg (fun _ : I => c) = c := by
  have hi : (Fintype.card I : ℝ) ≠ 0 := by positivity
  rw [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hi]

theorem avg_le [Nonempty I] {f : I → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) : avg f ≤ c :=
  (avg_mono hf).trans_eq (avg_const _)

theorem avg_add (f g : I → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by simp only [avg,Finset.sum_add_distrib,add_div]

theorem avg_sub (f g : I → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by simp only [avg,Finset.sum_sub_distrib,sub_div]

theorem avg_mul (c : ℝ) (f : I → ℝ) : avg (fun i => c * f i) = c * avg f := by
  simp only [avg,← Finset.mul_sum,mul_div_assoc]

theorem avg_mul' (f : I → ℝ) (c : ℝ) : avg (fun i => f i * c) = avg f * c := by
  simp only [avg,← Finset.sum_mul,div_mul_eq_mul_div]

theorem avg_prod (f : I × J → ℝ) :
    avg f = avg (fun i => avg (fun j => f (i,j))) := by
  simp only [avg,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,← Finset.sum_div]
  ring

theorem avg_equiv (e : I ≃ J) (f : I → ℝ) (g : J → ℝ) (he : ∀ i, f i = g (e i)) :
    avg f = avg g := by
  rw [avg,avg,Fintype.sum_equiv e f g he,Fintype.card_congr e]

theorem avg_comm (f : I → J → ℝ) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  have h := avg_equiv (Equiv.prodComm I J) (fun p => f p.1 p.2) (fun p => f p.2 p.1)
    (fun _ => rfl)
  rw [avg_prod,avg_prod (I := J) (J := I)] at h
  exact h

theorem avg_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : I → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun ω => avg (fun i => f i ω)) μ ∧
    (∫ ω, avg (fun i => f i ω) ∂μ) = avg (fun i => ∫ ω, f i ω ∂μ) := by
  simp only [avg]
  exact ⟨(integrable_finsetSum _ (fun i _ => hf i)).div_const _,
    by rw [integral_div,integral_finsetSum _ (fun i _ => hf i)]⟩

end ThreeSensors.FD
