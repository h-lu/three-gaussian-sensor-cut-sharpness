module

public import Solution.Cost

/-! Sequences of single-use experiments at positive real precisions.
The per-sensor bound can also be used on just the sensors with positive prices. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Asymptotics
open scoped Topology ENNReal

namespace ThreeSensors.Model

structure Run (M : Model) (C : ℝ → M.Policy → Prop) where
  b : ℕ → ℝ
  c : ℕ → M.Policy
  pos : ∀ n, 0 < b n
  tendsto : Tendsto b atTop atTop
  finite : ∀ n, M.FiniteLengths (c n)
  meets : ∀ n, C (b n) (c n)

variable {M : Model} {C : ℝ → M.Policy → Prop} {a : Triple}

namespace Run
variable (r : M.Run C)

def rate (n : ℕ) (i : Sensor) := M.lengths (r.c n) i / r.b n

theorem nonneg (n : ℕ) : 0 ≤ r.rate n :=
  fun i => div_nonneg (M.lengths_nonneg _ i) (r.pos n).le

theorem length_eq (n : ℕ) (i : Sensor) : M.lengths (r.c n) i = r.rate n i * r.b n :=
  (div_mul_cancel₀ _ (r.pos n).ne').symm

def upper (i : Sensor) (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, r.rate n i ≤ x + ε

theorem upper_of_tendsto {i : Sensor} {x : ℝ} (h : Tendsto (fun n => r.rate n i) atTop (𝓝 x)) :
    r.upper i x := fun _ he => h.eventually_le_const (lt_add_of_pos_right _ he)

theorem upper_ge_zero {i : Sensor} {x : ℝ} (h : r.upper i x) : 0 ≤ x := by
  by_contra! hx
  obtain ⟨n,hn⟩ := (h (-x/2) (by linarith)).exists
  linarith [show 0 ≤ r.rate n i from r.nonneg n i]

theorem sequential (h : ∀ i, r.upper i (a i)) : a ∈ M.sequential C := by
  refine ⟨fun i => r.upper_ge_zero (h i),r.b,r.tendsto,(along_iff r.tendsto).mpr ?_⟩
  intro ε he
  have hu : ∀ᶠ n in atTop, ∀ i, r.rate n i ≤ a i + ε :=
    eventually_all.mpr fun i => h i ε he
  filter_upwards [hu] with n hn
  refine ⟨r.c n,r.finite n,r.meets n,fun i => ?_⟩
  rw [r.length_eq,← add_mul]
  exact mul_le_mul_of_nonneg_right (hn i) (r.pos _).le

def subseq (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) : M.Run C where
  b := r.b ∘ φ
  c := r.c ∘ φ
  pos _ := r.pos _
  tendsto := r.tendsto.comp hφ
  finite _ := r.finite _
  meets _ := r.meets _

theorem sum_upper {S : Finset Sensor} {d : ℝ}
    (h : ∀ i ∈ S, r.upper i (a i))
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, d ≤ ∑ i ∈ S, r.rate n i + ε) :
    d ≤ ∑ i ∈ S, a i := by
  by_contra! hlt
  let e := (d - ∑ i ∈ S, a i) / ((S.card : ℝ) + 2)
  have he : 0 < e := div_pos (sub_pos.mpr hlt) (by positivity)
  have hu : ∀ᶠ n in atTop, ∀ i ∈ S, r.rate n i ≤ a i + e :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi => h i hi e he
  obtain ⟨n,h₁,h₂⟩ := (hu.and (hl e he)).exists
  have hh := Finset.sum_le_sum h₁
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hh
  have he' : ((S.card : ℝ)+2) * e = d - ∑ i ∈ S, a i := by
    exact mul_div_cancel₀ _ (by positivity : (S.card : ℝ)+2 ≠ 0)
  linarith

theorem sum_upper_const {S : Finset Sensor} {d K : ℝ}
    (h : ∀ i ∈ S, r.upper i (a i))
    (hl : ∀ᶠ n in atTop, d * r.b n ≤ (∑ i ∈ S, M.lengths (r.c n) i) + K) :
    d ≤ ∑ i ∈ S, a i := by
  apply r.sum_upper h
  intro ε he
  have ht : Tendsto (fun n => K / r.b n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop r.tendsto
  filter_upwards [hl,ht.eventually_le_const he] with n hn hn'
  have h' := (le_div_iff₀ (r.pos n)).mpr hn
  rw [add_div,Finset.sum_div] at h'
  exact h'.trans (add_le_add_right hn' _)

end Run

theorem sequential_iff_run :
    a ∈ M.sequential C ↔ ∃ r : M.Run C, ∀ i, r.upper i (a i) := by
  refine ⟨fun h => ?_,fun ⟨r,hr⟩ => r.sequential hr⟩
  choose b hb c hf hm hl using fun n : ℕ =>
    (sequential_iff.mp h).2 (1 / (n + 1)) (by positivity) (n + 1)
  have hp : ∀ n, 0 < b n := fun n => lt_of_lt_of_le (by positivity) (hb n)
  have ht : Tendsto b atTop atTop := tendsto_atTop_mono
    (fun n => le_trans (le_add_of_nonneg_right zero_le_one) (hb n)) tendsto_natCast_atTop_atTop
  refine ⟨⟨b,c,hp,ht,hf,hm⟩,fun i ε he => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const he] with n hn
  refine (div_le_iff₀ (hp n)).mpr ((hl n i).trans ?_)
  rw [add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hn (hp n).le) _

end ThreeSensors.Model
