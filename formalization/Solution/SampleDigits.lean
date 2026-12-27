module

public import Solution.ReportDigits
public import Solution.Residue
public import Solution.Refinement

/-! Every formal copy is a different scaling of the same reading. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Module
namespace ThreeSensors.FieldCode
variable {M : Model} {K : FieldOfData} [FiniteDimensional ℚ K] {l : ℕ}

theorem measurable_round : Measurable (rounded K) := by
  let f (z : Deg K → ℤ) := (dual K).symm fun i => (z i : ℚ)
  exact (measurable_of_countable f).comp (show Measurable (digits K) from
    Measurable.of_eval fun _ => (measurable_const.mul measurable_id).floor)

def sample (M : Model) (K : FieldOfData) [FiniteDimensional ℚ K]
    (s : Fin l → ℝ) (i : Sensor) (y : Vec (M.m i)) : Samples M K l i :=
  fun j k => rounded K (s j * y k)

theorem measurable_sample (s : Fin l → ℝ) (i : Sensor) :
    Measurable (sample M K s i) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun k =>
    measurable_round.comp (measurable_const.mul (PiLp.continuous_apply 2 (fun _ => ℝ) k).measurable)

def stack (K : FieldOfData) [FiniteDimensional ℚ K] (s : Fin l → ℝ) (x : M.X) :
    Batch M K l := fun i => sample M K s i (M.reading i x)

theorem near_layer (s : Fin l → ℝ) (x y : M.X) (j : Fin l) :
    Near (layer (stack K s x - stack K s y) j) (s j • (x-y) : M.X).val := by
  intro i k
  change Close (rounded K (s j * x.val i k) - rounded K (s j * y.val i k))
    (s j * (x.val i k - y.val i k))
  rw [mul_sub]
  exact rounded_sub K _ _

variable {a : Triple} {m p : ℕ}
namespace Exact
variable (e : Exact M K l a)

abbrev Labels (p m : ℕ) (i : Sensor) :=
  (Fin l → Fin (M.m i) → Deg K → Fin p) × (Fin (e.size i) → Fin m)

def label (hp : 0 < p) (hm : 0 < m) (d : ℕ) (δ : K) (i : Sensor) (w : Samples M K l i) :
    e.Labels p m i :=
  (fun j k t => residue hp (dual K (w j k) t),
   fun t => residue hm (d * e.send i (δ • w) t))

theorem measurable_label (hp : 0 < p) (hm : 0 < m) (d : ℕ) (δ : K) (s : Fin l → ℝ) (i : Sensor) :
    Measurable (e.label hp hm d δ i ∘ sample M K s i) := by
  have : Countable K := (dual K).injective.countable
  exact (measurable_of_countable _).comp (measurable_sample _ _)

omit [FiniteDimensional ℚ K] in
theorem card_labels (p g n : ℕ) (i : Sensor) :
    Fintype.card (e.Labels p (2^(g+n)) i) ≤
      2^(p * finrank ℚ K * M.m i * l + (g+n) * e.size i) := by
  simp only [Labels,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_add,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left
    (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _) _) _)

end Exact
end ThreeSensors.FieldCode
