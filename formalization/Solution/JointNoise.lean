module

public import Solution.NoiseEntropy

/-! Joint lower bounds for all subsets. At coordinates outside the
tested subset no label is needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
open Series
namespace Setting
variable {M : Model} {a : Triple} (P : Setting M a)
  {R : Finset (Submodule ℝ M.X)} (L : ∀ j, P.Lists j R)

abbrev activeDraw := grid P.W (M.active a)
abbrev base := P.activeDraw.map M.X.subtype

theorem active_words (S : Finset Sensor) : (P.words P.activeDraw.X S).H = ∑ j ∈ S, a j :=
  P.saturated (full P.W (M.active a)) (M.active a).subtype (ent_full _ _)
    (Submodule.range_subtype _).ge (A := ⊤) le_top S

theorem base_mem (i : Stage) (t : P.base.sample.I i) : P.base.X i t ∈ M.X :=
  (P.activeDraw.X i t).property

theorem base_visible (j : Sensor) (i : Stage) (t : P.base.sample.I i) :
    P.base.X i t j ∈ M.visible a j :=
  ⟨_,((full P.W (M.active a)).X i t).property,rfl⟩

variable (Z : ∀ j, Series P.W (Vec (M.m j)))

theorem word_from_diff (j : Sensor) (hz : Z j = (L j).Z) :
    ((P.word P.activeDraw.X j).left (pack Z).sample).h
      ((P.base.plus (pack Z).neg).value ⊓ Label.right P.base.sample (pack Z).lab) = 0 := by
  let W := pack Z
  let U := P.base.sample.prod W.sample
  let x : ∀ i, U.I i → Vec (M.m j) := fun i t => P.base.X i t.1 j
  let z : ∀ i, U.I i → Vec (M.m j) := fun i t => W.X i t.2 j
  have hx : P.Controlled x := (P.base.ctrl.map (coord _ j)).pull (fun _ => Prod.fst)
  have hw : P.Controlled z := (W.ctrl.map (coord _ j)).pull (fun _ => Prod.snd)
  have hℓ (i : Stage) (u v : W.sample.I i) (ω : P.W.Ω) (e : W.lab.rel i ω u v) :
      ∃ t r, W.X i u j = (L j).Z.X i t ∧ W.X i v j = (L j).Z.X i r ∧
        (L j).Z.lab.rel i ω t r := by
    have hh := pack_point Z j i u v ω e
    rwa [hz] at hh
  have hmem (i : Stage) (t : U.I i) : z i t ∈ M.visible a j := by
    obtain ⟨r,_,hr,_⟩ := hℓ i t.2 t.2 (Classical.ofNonempty : M.Trial) (Setoid.refl' _ _)
    unfold z
    rw [hr]
    exact (L j).mem i r
  have hp := (L j).difference hx hw (fun i t => P.base_visible j i t.1) hmem
  have he : (P.word P.activeDraw.X j).left W.sample = P.localLabel j x :=
    Label.ext (fun _ _ _ _ => ⟨And.left,fun e => ⟨e,trivial⟩⟩)
  rw [he]
  refine le_antisymm ((Label.h_mono _ ?_).trans_eq hp) (Label.nonneg _ _)
  intro i ω t u h
  constructor
  · obtain ⟨r,q,hr,hq,he'⟩ := hℓ i t.2 u.2 ω h.2.2
    have hm := (P.reads_rel j (L j).D (L j).Z.X i ω r q).mp he'
    apply (P.reads_rel j (L j).D z i ω t u).mpr
    unfold z
    rw [hr,hq]
    exact hm
  · have h₁ : P.base.X i t.1 + - W.X i t.2 = P.base.X i u.1 + - W.X i u.2 := h.1
    change x i t - z i t = x i u - z i u
    rw [sub_eq_add_neg,sub_eq_add_neg]
    exact congrFun h₁ j

theorem joint_noise (S : Finset Sensor) (hz : ∀ j ∈ S, Z j = (L j).Z) :
    (∑ j ∈ S, a j) + ∑ j, (Z j).ent ≤ (P.base.plus (pack Z).neg).ent := by
  rw [← P.active_words S,← pack_ent]
  apply P.base.noise_lower (pack Z) rfl (P.words P.activeDraw.X S)
  unfold words
  rw [Label.bundle_left]
  apply Label.bundle_zero
  exact fun j hj => P.word_from_diff L Z j (hz j hj)

end Setting
end ThreeSensors.Asymp
