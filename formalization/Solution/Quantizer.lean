module

public import Solution.Prefix
public import Solution.Rates
public import Mathlib.MeasureTheory.Function.Floor

/-! Dyadic quantization on unbounded Euclidean readings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace ThreeSensors
namespace Quantize

def box (m l : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-((2 : ℤ)^l)) (2^l)

theorem card_box (m l : ℕ) : (box m l).card ≤ 2^((l+2)*m) := by
  rw [box,Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  rw [Int.card_Icc,Int.toNat_le,pow_add]
  push_cast
  have h : 0 < (2 : ℤ)^l := by positivity
  omega

variable {m : ℕ}

def label (n : ℕ) (x : Vec m) : Fin m → ℤ := fun i => ⌊(2 : ℝ)^n * x i⌋

@[fun_prop] theorem measurable_label (n : ℕ) : Measurable (label (m := m) n) :=
  Measurable.of_eval fun i =>
    (measurable_const.mul (PiLp.continuous_apply 2 (fun _ => ℝ) i).measurable).floor

theorem mem_box (n : ℕ) (x : Vec m) : label n x ∈ box m (n+⌈‖x‖⌉₊) := by
  let k := ⌈‖x‖⌉₊
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have hk : (k : ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  have hi : |x i| ≤ 2^k := (PiLp.norm_apply_le x i).trans ((Nat.le_ceil _).trans hk)
  have hb : |(2 : ℝ)^n * x i| ≤ 2^(n+k) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n),pow_add]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  unfold label
  rw [Int.le_floor,Int.floor_le_iff]
  push_cast
  exact ⟨(abs_le.mp hb).1,(abs_le.mp hb).2.trans_lt (lt_add_one _)⟩

theorem floor_close {a b : ℝ} (h : ⌊a⌋ = ⌊b⌋) : |a - b| ≤ 1 := by
  have ha := Int.floor_le a
  have ha' := Int.lt_floor_add_one a
  rw [h] at ha ha'
  exact abs_le.mpr (by constructor <;> linarith [Int.floor_le b,Int.lt_floor_add_one b])

theorem norm_le {x : Vec m} {C : ℝ} (h : ∀ i, |x i| ≤ C) :
    ‖x‖ ≤ Real.sqrt (m * C^2) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin m, C^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp

theorem diameter {x y : Vec m} {n : ℕ} (h : label n x = label n y) :
    ‖(2 : ℝ)^n • (x-y)‖ ≤ Real.sqrt m := by
  suffices ∀ i, |((2 : ℝ)^n • (x-y)) i| ≤ 1 by simpa using norm_le this
  intro i
  change |(2 : ℝ)^n * (x i - y i)| ≤ 1
  rw [mul_sub]
  exact floor_close (congrFun h i)

theorem code (m n : ℕ) :
    ∃ c : LocalCode (Vec m),
      (∀ x, ((c.send x).length : ℝ) ≤ m * (n : ℝ) + (m+1 : ℝ)*(‖x‖+3)) ∧
      ∀ x y, c.send x = c.send y → ‖(2 : ℝ)^n • (x-y)‖ ≤ Real.sqrt m := by
  obtain ⟨c,hl,he⟩ := LocalCode.packet (fun x : Vec m => ⌈‖x‖⌉₊) (label n)
    measurable_norm.nat_ceil (measurable_label n) (fun k => box m (n+k))
    (fun k => (n+k+2)*m) (mem_box n) (fun k => card_box m (n+k))
  refine ⟨c,fun x => ?_,fun x y h => diameter (he x y h).2⟩
  rw [hl]
  push_cast
  nlinarith [Nat.ceil_lt_add_one (norm_nonneg x)]

end Quantize

/-- A fixed error factor may be absorbed by a fixed number of additional bits
of precision. No integrality assumption is made on the requested precision. -/
theorem scaled_error {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} {K b : ℝ} {g n : ℕ} (hk : K ≤ (2 : ℝ)^g) (hn : ⌈b⌉₊ + g ≤ n)
    (h : ‖(2 : ℝ)^n • v‖ ≤ K) : ‖v‖ ≤ (2 : ℝ) ^ (-b) := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at h
  have hb : (2 : ℝ)^b ≤ (2 : ℝ)^⌈b⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have he : (2 : ℝ)^b * 2^g ≤ 2^n := by
    refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (2 : ℝ)^g)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) hn
  rw [Real.rpow_neg (by norm_num),← one_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2 : ℝ)^g)
  rw [one_mul,mul_assoc,mul_comm ‖v‖]
  exact ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans h).trans hk

namespace Model
variable {M : Model}

/-- An integrable length allowance may depend on the trial, sensor and model
but is fixed across the precision parameter. -/
theorem overhead_of_scaled_codes [IsProbabilityMeasure M.μ] {a : Triple} (ha : 0 ≤ a)
    (K : ℝ) (t : Sensor → M.Trial → ℝ) (ht : ∀ i, Integrable (t i) M.law)
    (hc : ∀ᶠ n : ℕ in atTop, ∃ L : M.Codes,
      (∀ x y, M.report L x = M.report L y → ‖(2 : ℝ)^n • (M.F x - M.F y)‖ ≤ K) ∧
      ∀ i ω, M.bits (M.policy L) i ω ≤ a i * (n : ℝ) + t i ω) :
    M.BoundedOverhead a := by
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun i =>
    a i * (1 + (g : ℝ)) + ∫ ω, t i ω ∂M.law)
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  have htop : Tendsto (fun b : ℝ => ⌈b⌉₊ + g) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_add_right _ _) tendsto_nat_ceil_atTop
  filter_upwards [htop.eventually hc,eventually_ge_atTop 0] with b hb hb'
  obtain ⟨L,he,hl⟩ := hb
  have hlen := fun i => bound_bits (ht i) (hl i)
  refine ⟨M.policy L,fun i => (hlen i).1,uniform_policy
    (fun x y h => scaled_error hg.le le_rfl (he x y h)),fun i => (hlen i).2.trans ?_⟩
  rw [Nat.cast_add]
  calc
    _ ≤ a i * (b + 1 + g) + ∫ ω, t i ω ∂M.law := by
      gcongr
      · exact ha i
      · exact (Nat.ceil_lt_add_one hb').le
    _ = a i * b + (a i * (1 + g) + ∫ ω, t i ω ∂M.law) := by ring
    _ ≤ _ := add_le_add_right ((hB (Set.mem_range_self i)).trans (le_max_right _ _)) _

def rawBudget (M : Model) : Triple := fun i => M.m i

theorem rawBudget_nonneg (M : Model) : 0 ≤ M.rawBudget := fun i => Nat.cast_nonneg (M.m i)

theorem Valid.raw_overhead (h : M.Valid) : M.BoundedOverhead M.rawBudget := by
  let := h.prob
  let R := ∑ i, Real.sqrt (M.m i)
  let t (i : Sensor) (ω : M.Trial) := ((M.m i : ℝ) + 1) * (‖ω.1‖ + 3)
  have ht (i : Sensor) : Integrable (t i) M.law :=
    (((h.2.2.1.norm.comp_fst seedLaw).add (integrable_const (3 : ℝ)))).const_mul _
  refine overhead_of_scaled_codes M.rawBudget_nonneg (‖M.F.toContinuousLinearMap‖ * R)
    t ht (.of_forall fun n => ?_)
  choose L hl hd using fun i => Quantize.code (M.m i) n
  refine ⟨L,?_,fun i ω => (hl i _).trans ?_⟩
  · intro x y he
    have hx : ‖(2 : ℝ)^n • (x-y)‖ ≤ R := by
      rw [← Submodule.norm_coe]
      refine (pi_norm_le_iff_of_nonneg (by unfold R; positivity)).mpr fun i => ?_
      exact (hd i _ _ (congrFun he i)).trans
        (Finset.single_le_sum (f := fun j => Real.sqrt (M.m j))
          (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ i))
    rw [← map_sub,← map_smul]
    exact (M.F.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  · exact add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add_left (norm_le_pi_norm ω.1.val i) _) (by positivity)) _

theorem Valid.uniform_exists (h : M.Valid) (b : ℝ) :
    ∃ c : M.Policy, M.FiniteLengths c ∧ M.Uniform b c := by
  obtain ⟨_,_,he⟩ := h.raw_overhead
  obtain ⟨_,⟨c,hf,hu,_⟩,hb⟩ := (he.and (eventually_ge_atTop b)).exists
  exact ⟨c,hf,hu.mono hb⟩

theorem Valid.mse_exists (h : M.Valid) (b : ℝ) :
    ∃ c : M.Policy, M.FiniteLengths c ∧ M.MSE b c := by
  let := h.prob
  obtain ⟨c,hf,hu⟩ := h.uniform_exists b
  exact ⟨c,hf,hu.mse⟩

end Model
end ThreeSensors
