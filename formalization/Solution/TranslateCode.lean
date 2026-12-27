module

public import Solution.Rounded

/-! A physical prefix word for a covered mesh, with a deterministic error
guarantee on the entire coordinate space. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace ThreeSensors.Quantize

variable {m n w : ℕ} {A : Type} {Z : Finset A} {f : A → Coords m}

theorem translate_cover (hz : Z.Nonempty) (hb : ∀ a ∈ Z, ‖f a‖ ≤ 2^n)
    (hinj : ∀ a ∈ Z, ∀ b ∈ Z, ‖f a - f b‖ ≤ 1 → a = b)
    (hw : ((n+2)*m+1) * 2^((n+3)*m) ≤ 2^w * Z.card) :
    ∃ C : Finset (IntegerPoint m), C.card ≤ 2^w ∧
    ∀ v ∈ box m n, ∃ t ∈ C, ∃ a ∈ Z, v = t + round (f a) := by
  classical
  let W := Z.image (round ∘ f)
  have hi : W.card = Z.card :=
    Finset.card_image_of_injOn fun a ha b hb he => hinj a ha b hb (round_close he)
  have hh (x) (hx : x ∈ box m n) (z) (h : z ∈ W) : x-z ∈ box m (n+1) := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact box_sub hx (round_box (hb a ha))
  obtain ⟨C,hc,he⟩ := cover (show (box m n).Nonempty from ⟨_,zero_box m n⟩)
    (show W.Nonempty from Finset.image_nonempty.mpr hz) hh (card_box m n)
    (N := 2^w) (by rw [hi]; exact (Nat.mul_le_mul_left _ (card_box m (n+1))).trans hw)
  refine ⟨C,hc,fun v hv => ?_⟩
  obtain ⟨t,ht,z,hz,h⟩ := he v hv
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨t,ht,a,ha,h⟩

theorem translate_word (hz : Z.Nonempty) (hb : ∀ a ∈ Z, ‖f a‖ ≤ 2^n)
    (hinj : ∀ a ∈ Z, ∀ b ∈ Z, ‖f a - f b‖ ≤ 1 → a = b)
    (hw : ((n+2)*m+1) * 2^((n+3)*m) ≤ 2^w * Z.card) :
    ∃ c : LocalCode (Coords m),
      (∀ x, ((c.send x).length : ℝ) ≤ w + (m+1:ℝ) * (‖x‖+3)) ∧
      ∀ x y, c.send x = c.send y → ∃ a ∈ Z, ∃ b ∈ Z,
        ‖(2:ℝ)^n • (x-y) - (f a - f b)‖ ≤ 2 := by
  classical
  obtain ⟨C,hc,h⟩ := translate_cover hz hb hinj hw
  have hh (v : IntegerPoint m) : ∃ t, v ∈ box m n → t ∈ C ∧ ∃ a ∈ Z, v = t + round (f a) := by
    by_cases hv : v ∈ box m n
    · obtain ⟨t,ht,he⟩ := h v hv
      exact ⟨t,fun _ => ⟨ht,he⟩⟩
    · exact ⟨0,fun he => (hv he).elim⟩
  choose t ht using hh
  let T (x : Coords m) := t (round (fine n x))
  have hT (x : Coords m) := ht _ (fine_box n x)
  have hm : Measurable T := (measurable_of_countable t).comp
    (round_measurable.comp (fine_measurable _))
  obtain ⟨c,hl,he⟩ := LocalCode.packet (fun x : Coords m => ⌈‖x‖⌉₊)
    (fun x => (round x,T x)) measurable_norm.nat_ceil (round_measurable.prodMk hm)
    (fun k => box m k ×ˢ C) (fun k => (k+2)*m+w)
    (fun x => Finset.mem_product.mpr ⟨coarse_box x,(hT x).1⟩) (fun k => by
      rw [Finset.card_product,pow_add]
      exact Nat.mul_le_mul (card_box _ _) hc)
  refine ⟨c,fun x => ?_,fun x y he' => ?_⟩
  · rw [hl]
    push_cast
    nlinarith [Nat.ceil_lt_add_one (norm_nonneg x)]
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj (he x y he').2
    obtain ⟨a,ha,hx⟩ := (hT x).2
    obtain ⟨b,hb,hy⟩ := (hT y).2
    unfold T at h₂
    rw [h₂] at hx
    exact ⟨a,ha,b,hb,same_translate h₁ hx hy⟩

end ThreeSensors.Quantize
