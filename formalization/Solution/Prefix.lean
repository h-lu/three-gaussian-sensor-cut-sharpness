module

public import Solution.Experiment

/-! Binary prefix codes on an entire local reading space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory InformationTheory
open scoped unitInterval
namespace ThreeSensors

structure LocalCode (X : Type) [MeasurableSpace X] where
  send : X → Word
  measurable : Measurable send
  prefixFree : IsPrefixFree (Set.range send)
  nonemptyWords : [] ∉ Set.range send

namespace LocalCode
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

def unary : ℕ → Word
  | 0 => [false]
  | k+1 => true :: unary k

@[simp] theorem length_unary (k : ℕ) : (unary k).length = k+1 := by
  induction k <;> simp [unary, *]

theorem unary_prefix {k l : ℕ} {u v : Word}
    (h : unary k ++ u <+: unary l ++ v) : k = l := by
  induction k generalizing l with
  | zero => cases l <;> simp_all [unary, List.cons_prefix_cons]
  | succ k ih =>
    cases l with
    | zero => simp [unary, List.cons_prefix_cons] at h
    | succ l =>
      exact congrArg Nat.succ (ih (List.cons_prefix_cons.mp h).2)

theorem fixed (A : Type) [Fintype A] (w : ℕ) (hw : Fintype.card A ≤ 2^w) :
    ∃ f : A → Word, Function.Injective f ∧ ∀ a, (f a).length = w := by
  obtain ⟨e⟩ : Nonempty (A ↪ (Fin w → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hw)
  exact ⟨List.ofFn ∘ e,List.ofFn_injective.comp e.injective,fun a => List.length_ofFn⟩

/-- Encode a countable index by a unary radius followed by a fixed-width label
within that radius. The width may depend on the radius. -/
theorem packet [Countable Y] [MeasurableSingletonClass Y]
    (r : X → ℕ) (y : X → Y) (hr : Measurable r) (hy : Measurable y)
    (S : ℕ → Finset Y) (w : ℕ → ℕ)
    (hS : ∀ x, y x ∈ S (r x)) (hw : ∀ k, (S k).card ≤ 2^(w k)) :
    ∃ c : LocalCode X, (∀ x, (c.send x).length = r x + 1 + w (r x)) ∧
      ∀ x x', c.send x = c.send x' → r x = r x' ∧ y x = y x' := by
  classical
  choose f hf hlen using fun k => fixed (S k) (w k) (by simpa using hw k)
  let T := {a : ℕ × Y | a.2 ∈ S a.1}
  let a (x : X) : T := ⟨(r x,y x),hS x⟩
  let pack (t : T) := unary t.val.1 ++ f t.val.1 ⟨t.val.2,t.property⟩
  have hp (t u : T) (h : pack t <+: pack u) : t = u := by
    rcases t with ⟨⟨k,b⟩,ht⟩
    rcases u with ⟨⟨l,d⟩,hu⟩
    change unary k ++ f k ⟨b,ht⟩ <+: unary l ++ f l ⟨d,hu⟩ at h
    obtain rfl := unary_prefix h
    have hh := h.eq_of_length (by simp [hlen])
    have he := hf k (List.append_cancel_left hh)
    obtain rfl : b = d := congrArg Subtype.val he
    rfl
  have hm : Measurable (pack ∘ a) :=
    (measurable_of_countable pack).comp ((hr.prodMk hy).subtype_mk)
  have hL (x : X) : ((pack ∘ a) x).length = r x + 1 + w (r x) := by
    simp [pack,a,hlen]
  refine ⟨⟨pack ∘ a,hm,?_,?_⟩,hL,?_⟩
  · rintro _ ⟨x,rfl⟩ _ ⟨x',rfl⟩ h
    exact congrArg pack (hp _ _ h)
  · rintro ⟨x,hx⟩
    have he := hL x
    rw [hx, List.length_nil] at he
    omega
  · intro x x' h
    have e := hp (a x) (a x') ((show pack (a x) = pack (a x') from h) ▸ List.prefix_rfl)
    exact ⟨congrArg (fun t : T => t.val.1) e,congrArg (fun t : T => t.val.2) e⟩

def pull (c : LocalCode Y) (f : X → Y) (hf : Measurable f) : LocalCode X where
  send := c.send ∘ f
  measurable := c.measurable.comp hf
  prefixFree := c.prefixFree.anti (Set.range_comp_subset_range _ _)
  nonemptyWords h := c.nonemptyWords (Set.range_comp_subset_range _ _ h)

theorem split (c : LocalCode X) (x y : X) {u v : Word}
    (h : c.send x ++ u <+: c.send y ++ v) : c.send x = c.send y ∧ u <+: v := by
  obtain ⟨w,hw⟩ := h
  rw [List.append_assoc] at hw
  have he : c.send x = c.send y := by
    rcases List.append_eq_append_iff.mp hw with ⟨t,ht,_⟩ | ⟨t,ht,_⟩
    · exact c.prefixFree _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ ⟨t,ht.symm⟩
    · exact (c.prefixFree _ ⟨y,rfl⟩ _ ⟨x,rfl⟩ ⟨t,ht.symm⟩).symm
  rw [he] at hw
  exact ⟨he,w,List.append_cancel_left hw⟩

def append (c d : LocalCode X) : LocalCode X where
  send x := c.send x ++ d.send x
  measurable := (measurable_of_countable (fun t : Word × Word => t.1 ++ t.2)).comp
    (c.measurable.prodMk d.measurable)
  prefixFree := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    obtain ⟨he,h'⟩ := c.split x y h
    change c.send x ++ d.send x = c.send y ++ d.send y
    rw [he, d.prefixFree _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h']
  nonemptyWords := by
    rintro ⟨x,h⟩
    exact c.nonemptyWords ⟨x,(List.append_eq_nil_iff.mp h).1⟩

theorem append_eq_iff (c d : LocalCode X) (x y : X) :
    (c.append d).send x = (c.append d).send y ↔ c.send x = c.send y ∧ d.send x = d.send y := by
  change c.send x ++ d.send x = c.send y ++ d.send y ↔ _
  refine ⟨fun h => ?_, fun ⟨h,g⟩ => by rw [h,g]⟩
  have he := (c.split x y (u := d.send x) (v := d.send y) (by rw [h])).1
  rw [he] at h
  exact ⟨he,List.append_cancel_left h⟩

end LocalCode

namespace Model

abbrev Codes (M : Model) := (i : Sensor) → LocalCode (Vec (M.m i))

variable {M : Model}

def report (M : Model) (L : M.Codes) (x : M.X) (i : Sensor) :=
  (L i).send (M.reading i x)

open Classical in
def representative (M : Model) (L : M.Codes) (w : Sensor → Word) : M.X :=
  if h : ∃ x, M.report L x = w then h.choose else 0

theorem report_representative (M : Model) (L : M.Codes) (x : M.X) :
    M.report L (M.representative L (M.report L x)) = M.report L x := by
  have h : ∃ y, M.report L y = M.report L x := ⟨x,rfl⟩
  rw [representative,dite_eq_left h]
  exact h.choose_spec

def policy (M : Model) (L : M.Codes) : M.Policy where
  alphabet i := Set.range (L i).send
  prefixFree i := (L i).prefixFree
  nonemptyWords i := (L i).nonemptyWords
  send i t := (L i).send t.1
  send_measurable i := (L i).measurable.comp measurable_fst
  send_mem _ x := ⟨x.1,rfl⟩
  decode t := M.F (M.representative L t.1)
  decode_measurable :=
    (measurable_of_countable (M.F ∘ M.representative L)).comp measurable_fst

theorem uniform_policy {b : ℝ} {L : M.Codes}
    (h : ∀ x y, M.report L x = M.report L y → ‖M.F x - M.F y‖ ≤ (2 : ℝ) ^ (-b)) :
    M.Uniform b (M.policy L) :=
  ⟨⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩,fun x _ =>
    h _ x (M.report_representative L x)⟩

theorem bound_bits [IsProbabilityMeasure M.μ] {c : M.Policy} {i : Sensor}
    {R : ℝ} {g : M.Trial → ℝ} (hg : Integrable g M.law)
    (h : ∀ ω, M.bits c i ω ≤ R + g ω) :
    Integrable (M.bits c i) M.law ∧ M.lengths c i ≤ R + ∫ ω, g ω ∂M.law := by
  have hc := integrable_const (μ := M.law) R
  have hi : Integrable (M.bits c i) M.law := (hc.add hg).mono'
    (M.measurable_bits c i).aestronglyMeasurable (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (M.bits_ge_one c i ω))]
      exact h ω)
  refine ⟨hi, (integral_mono hi (hc.add hg) h).trans_eq ?_⟩
  simp [integral_add hc hg]

end Model
end ThreeSensors
