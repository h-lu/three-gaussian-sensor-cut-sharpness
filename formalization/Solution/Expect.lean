module

public import Solution.Stages

/-! A common probability space for the center and all private seeds.
Laws of the finite perturbations are handled separately. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
open scoped Topology
namespace ThreeSensors.Asymp

structure World extends Scale where
  Ω : Type
  [meas : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]

attribute [instance] World.meas World.prob

def Process.world {M : Model} {a : Triple} (P : Process M a) (hm : M.Valid) : World where
  toScale := P.toScale
  Ω := M.Trial
  μ := M.law
  prob := by let := hm.prob; infer_instance

namespace World
variable (s : World)

abbrev Functionals := Stage → s.Ω → ℝ
def expect (f : s.Functionals) (i : Stage) := (∫ ω, f i ω ∂s.μ) / s.unit i
def limit (f : s.Functionals) := limUnder along (s.expect f)

structure Val (f : s.Functionals) (x : ℝ) : Prop where
  finite : ∀ i, Integrable (f i) s.μ
  tendsto : Tendsto (s.expect f) along (𝓝 x)

namespace Val
variable {s} {f g : s.Functionals} {x y : ℝ}

theorem eq_limit (hf : s.Val f x) : s.limit f = x := hf.tendsto.limUnder_eq

theorem mono (hf : s.Val f x) (hg : s.Val g y) (he : ∀ᶠ i in along, ∀ ω, f i ω ≤ g i ω) :
    x ≤ y := by
  apply le_of_tendsto_of_tendsto hf.tendsto hg.tendsto
  filter_upwards [he] with i hi
  exact div_le_div_of_nonneg_right (integral_mono (hf.finite i) (hg.finite i) hi) (s.unit_pos _).le

theorem le (hf : s.Val f x) (hg : s.Val g y) (he : ∀ i ω, f i ω ≤ g i ω) :
    x ≤ y := hf.mono hg (.of_forall he)

theorem eq (hf : s.Val f x) (hg : s.Val g y) (he : ∀ i ω, f i ω = g i ω) :
    x = y := le_antisymm (hf.le hg fun i ω => (he i ω).le) (hg.le hf fun i ω => (he i ω).ge)

theorem add (hf : s.Val f x) (hg : s.Val g y) : s.Val (fun i ω => f i ω + g i ω) (x+y) := by
  refine ⟨fun i => (hf.finite i).add (hg.finite i),?_⟩
  exact (hf.tendsto.add hg.tendsto).congr' (.of_forall fun i => by
    simp only [expect,integral_add (hf.finite _) (hg.finite _),add_div])

theorem sub (hf : s.Val f x) (hg : s.Val g y) : s.Val (fun i ω => f i ω - g i ω) (x-y) := by
  refine ⟨fun i => (hf.finite i).sub (hg.finite i),?_⟩
  exact (hf.tendsto.sub hg.tendsto).congr' (.of_forall fun i => by
    simp only [expect,integral_sub (hf.finite _) (hg.finite _),sub_div])

theorem mul (c : ℝ) (hf : s.Val f x) : s.Val (fun i ω => c * f i ω) (c*x) := by
  refine ⟨fun i => (hf.finite i).const_mul _,?_⟩
  exact (hf.tendsto.const_mul c).congr' (.of_forall fun i => by
    simp only [expect,integral_const_mul,mul_div_assoc])

theorem deterministic {u : Stage → ℝ} (hu : Tendsto (fun i => u i / s.unit i) along (𝓝 x)) :
    s.Val (fun i _ => u i) x := by
  refine ⟨fun _ => integrable_const _,?_⟩
  unfold expect
  simpa using hu

theorem const (s : World) (x : ℝ) : s.Val (fun _ _ => x) 0 :=
  deterministic (tendsto_const_nhds.div_atTop s.unit_top)

theorem scale (s : World) (x : ℝ) : s.Val (fun i _ => x * s.unit i) x :=
  deterministic (by simpa only [mul_div_cancel_right₀ _ (s.unit_pos _).ne'] using
    (tendsto_const_nhds (x := x) (f := along)))

theorem nonneg (hf : s.Val f x) (hn : ∀ i ω, 0 ≤ f i ω) : 0 ≤ x :=
  (const s 0).le hf hn

theorem of_bounded {C : ℝ} (hm : ∀ i, Measurable (f i)) (hn : ∀ i ω, 0 ≤ f i ω)
    (hu : ∀ i ω, f i ω ≤ C * s.unit i) : s.Val f (s.limit f) := by
  have hi (i : Stage) : Integrable (f i) s.μ :=
    (integrable_const _).mono' (hm i).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (hn i ω)]; exact hu i ω)
  refine ⟨hi,converge_bounded (a := 0) (b := C) (.of_forall fun i => ⟨?_,?_⟩)⟩
  · exact div_nonneg (integral_nonneg (hn i)) (s.unit_pos i).le
  · apply (div_le_iff₀ (s.unit_pos i)).mpr
    simpa using integral_mono (μ := s.μ) (hi i) (integrable_const _) (hu i)

end Val
end World
end ThreeSensors.Asymp
