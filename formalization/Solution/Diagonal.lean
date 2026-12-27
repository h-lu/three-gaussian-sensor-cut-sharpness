module

public import Solution.KernelRank

/-! Diagonal choices on a common scale and pointwise bounds on tests
of measurable label entropies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
open scoped Topology
namespace ThreeSensors.Asymp

def radius (i : Stage) := √(1/width i)

theorem radius_zero : Tendsto radius along (𝓝 0) := by
  simpa only [sqrt_zero] using! shrink.sqrt

theorem Scale.Controlled.radius {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Scale} {I : Stage → Type} {x : ∀ i, I i → E} (hx : s.Controlled x) :
    ∀ᶠ i in along, ∀ t, ‖x i t‖ ≤ Asymp.radius i := by
  obtain ⟨d,f,hf⟩ := hx
  obtain ⟨K,hK,h⟩ := upper_linear f
  filter_upwards [width_top.eventually (eventually_ge_atTop (K^2))] with i hi t
  obtain ⟨y,hy⟩ := hf i t
  rw [← hy]
  refine (h _).trans ((mul_le_mul_of_nonneg_left (s.point_norm d i y) hK.le).trans ?_)
  have := width_pos i
  rw [Asymp.radius,le_sqrt (by positivity) (by positivity)]
  field_simp
  exact hi

theorem uniform_test {E : Type} [NormedAddCommGroup E] {V : Set E}
    (hz : (0:E) ∈ V) (f : Stage → E → ℝ) {c : ℝ}
    (h : ∀ w : Stage → E, Tendsto w along (𝓝 0) → (∀ i, w i ∈ V) →
      ∀ᶠ i in along, f i (w i) ≤ c) :
    ∀ᶠ i in along, ∀ u ∈ V, ‖u‖ ≤ radius i → f i u ≤ c := by
  classical
  have he (i) : ∃ u ∈ V, ‖u‖ ≤ radius i ∧
      (f i u ≤ c → ∀ v ∈ V, ‖v‖ ≤ radius i → f i v ≤ c) := by
    by_cases ht : ∀ v ∈ V, ‖v‖ ≤ radius i → f i v ≤ c
    · exact ⟨0,hz,by rw [norm_zero]; exact sqrt_nonneg _,fun _ => ht⟩
    push Not at ht
    obtain ⟨v,hv,hv',hp⟩ := ht
    exact ⟨v,hv,hv',fun hl => (hp.not_ge hl).elim⟩
  choose w hw hnorm htest using he
  have ht := tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds radius_zero
      (fun i => norm_nonneg (w i)) hnorm)
  exact (h w ht hw).mono htest

theorem diagonal_test {D : Type} {legal : D → Prop} (test : Stage → D → ℝ → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ d, legal d ∧ ∀ᶠ i in along, test i d ε) :
    ∃ d : Stage → D, (∀ i, legal (d i)) ∧
      ∃ e : Stage → ℝ, Tendsto e along (𝓝 0) ∧ ∀ᶠ i in along, test i (d i) (e i) := by
  classical
  choose d hd ht using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  let A (i : Stage) (n : ℕ) := test i (d n) (1/((n:ℝ)+1))
  let k (i : Stage) := Nat.findGreatest (A i) i.2
  have hk : Tendsto k along atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [grows.eventually (eventually_ge_atTop n),ht n] with i hi he
    exact Nat.le_findGreatest hi he
  refine ⟨fun i => d (k i),fun i => hd _,_,tendsto_one_div_add_atTop_nhds_zero_nat.comp hk,?_⟩
  filter_upwards [ht 0] with i hi
  exact Nat.findGreatest_spec (P := A i) (Nat.zero_le _) hi

namespace Label
variable {s : World} {U : Sample s}

def select (L : Stage → Label U) : Label U :=
  ⟨fun i => (L i).rel i,fun i => (L i).meas i⟩

def cost (L A : Label U) := s.expect (fun i ω => FD.h (L.rel i ω) (A.rel i ω))

theorem cost_limit (L A : Label U) : Tendsto (L.cost A) along (𝓝 (L.h A)) :=
  (L.val A).tendsto

theorem cost_le (L A : Label U) {c : ℝ} (h : L.h A < c) :
    ∀ᶠ i in along, L.cost A i ≤ c := (L.cost_limit A).eventually_le_const h

theorem zero_cost (L A : Label U) {e : Stage → ℝ} (he : Tendsto e along (𝓝 0))
    (h : ∀ᶠ i in along, L.cost A i ≤ e i) : L.h A = 0 :=
  le_antisymm (le_of_tendsto_of_tendsto (L.cost_limit A) he h) (L.nonneg A)

theorem cost_eq {L A K B : Label U} {i : Stage}
    (hl : ∀ ω, L.rel i ω = K.rel i ω) (ha : ∀ ω, A.rel i ω = B.rel i ω) :
    L.cost A i = K.cost B i := by simp only [cost,World.expect,hl,ha]

end Label
end ThreeSensors.Asymp
