module

public import Solution.Average

/-! Finite integral bounds, closed under nonnegative linear combinations
and finite averages. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace ThreeSensors

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ} {x y t : ℝ}

structure IntegralBound (μ : Measure Ω) (f : Ω → ℝ) (x : ℝ) : Prop where
  finite : Integrable f μ
  le : (∫ ω, f ω ∂μ) ≤ x

namespace IntegralBound

theorem add (hf : IntegralBound μ f x) (hg : IntegralBound μ g y) :
    IntegralBound μ (fun ω => f ω + g ω) (x+y) :=
  ⟨hf.finite.add hg.finite,(integral_add hf.finite hg.finite).trans_le
    (add_le_add hf.le hg.le)⟩

theorem left (hf : IntegralBound μ f x) (ht : 0 ≤ t) :
    IntegralBound μ (fun ω => t * f ω) (t*x) :=
  ⟨hf.finite.const_mul _,by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hf.le ht⟩

theorem right (hf : IntegralBound μ f x) (ht : 0 ≤ t) :
    IntegralBound μ (fun ω => f ω * t) (x*t) :=
  ⟨hf.finite.mul_const _,by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right hf.le ht⟩

theorem avg [Fintype I] [Nonempty I] {f : I → Ω → ℝ} (hf : ∀ i, IntegralBound μ (f i) x) :
    IntegralBound μ (fun ω => FD.avg (fun i => f i ω)) x :=
  let h := FD.avg_integral (f := f) (μ := μ) (fun i => (hf i).finite)
  ⟨h.1,h.2.trans_le (FD.avg_le (fun i => (hf i).le))⟩

theorem const [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ 1) (ht : 0 ≤ t) :
    IntegralBound μ (fun _ => t) t :=
  ⟨integrable_const _,by rw [integral_const,smul_eq_mul];exact mul_le_of_le_one_left ht hμ⟩

theorem lower [IsFiniteMeasure μ] (hf : IntegralBound μ f x) (ht : ∀ ω, t ≤ f ω) :
    μ.real Set.univ * t ≤ x := by
  simpa only [integral_const,smul_eq_mul] using
    (integral_mono (integrable_const _) hf.finite ht).trans hf.le

end IntegralBound
end ThreeSensors
