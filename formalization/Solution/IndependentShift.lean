module

public import Solution.Absorb

/-! An auxiliary independent full draw turns an entropy estimate for
fixed shifts into one for dependent small shifts. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp

namespace Label
variable {s : World} {U V : Sample s}

theorem remove_independent {C B A T Q : Label U} (ha : A ≤ Q) (hi : T.H ≤ T.h A)
    (ht : T ≤ B) (hc : T ⊓ Q ≤ C) (he : C.h (B ⊓ A) = 0) :
    C.h (B ⊓ Q) = 0 := by
  have h₁ := C.compare A (B ⊓ Q)
  have h₂ := A.compare T Q
  have h₃ : A ⊓ (B ⊓ Q) = B ⊓ A := by rw [inf_comm,inf_assoc,inf_eq_right.mpr ha]
  rw [h₃,he] at h₁
  rw [inf_eq_left.mpr ha] at h₂
  have hl : T ⊓ Q ≤ C ⊓ (B ⊓ Q) :=
    le_inf hc (inf_le_inf_right _ ht)
  have hm := A.h_mono (show B ⊓ Q ≤ Q from inf_le_right)
  refine le_antisymm ?_ (Label.nonneg _ _)
  linarith only [h₁,h₂,hi,T.h_le_H Q,A.h_mono hl,hm]

theorem swap_inf (L K : Label (U.prod V)) : (L ⊓ K).swap = L.swap ⊓ K.swap := rfl

theorem slice_inf (L K : Label (U.prod V)) (v : ∀ i, V.I i) :
    (L ⊓ K).slice v = L.slice v ⊓ K.slice v := rfl

theorem h_slice_left (P K : Label (U.prod V)) {r : ℝ}
    (h : ∀ j : ∀ i, U.I i, (P.swap.slice j).h (K.swap.slice j) = r) :
    P.h (K ⊓ (⊥ : Label U).left V) = r := by
  rw [← swap_h,swap_inf,left,swap_prod]
  exact h_slice _ _ h

theorem h_const_add {E : Type} [AddCommGroup E] (x : ∀ i, U.I i → E)
    (y : ∀ i, V.I i → E) :
    (ker (U := U.prod V) (fun i t => x i t.1 + y i t.2)).h
      ((⊥ : Label U).left V) = (ker y).H := by
  rw [← top_inf_eq ((⊥ : Label U).left V)]
  apply h_slice_left
  intro u
  have ht : (⊤ : Label (U.prod V)).swap.slice u = ⊤ := rfl
  rw [ht,h_top]
  congr 1
  apply ext
  intro i _ t r
  exact add_right_inj (x i (u i))

end Label

namespace Setting
variable {M : Model} {a : Triple} (P : Setting M a) (j : Sensor)
  (D : Stage → Offsets M j) {U V : Sample P.W}
  (x z : ∀ i, U.I i → Vec (M.m j)) (y : ∀ i, V.I i → Vec (M.m j))

theorem shift_reads_h {u : Stage → Vec (M.m j)} (hu : Filter.Tendsto u along (nhds 0))
    (Q : Label U) (hq : ∀ w, P.shift w Q = Q) :
    (P.reads j D (fun i t => x i t + u i)).h
      (P.reads j D (fun i t => z i t + u i) ⊓ Q) =
    (P.reads j D x).h (P.reads j D z ⊓ Q) := by
  obtain ⟨w,hw,he⟩ := P.small_lift j hu
  have h := P.shift_h hw (P.reads j D x) (P.reads j D z ⊓ Q)
  have ht : P.shift w (P.reads j D z ⊓ Q) =
      P.shift w (P.reads j D z) ⊓ P.shift w Q := rfl
  rw [ht,hq,P.shift_reads,P.shift_reads] at h
  simpa only [he] using h

theorem sumReads_h (hy : Tiny y) (Q : Label U) (hq : ∀ w, P.shift w Q = Q) :
    (P.sumReads j D x y).h (P.sumReads j D z y ⊓ Q.left V ⊓ Label.right U ⊥) =
    (P.reads j D x).h (P.reads j D z ⊓ Q) := by
  apply Label.h_slice
  intro v
  rw [Label.slice_inf,Label.slice_left,P.sumReads_slice,P.sumReads_slice]
  exact P.shift_reads_h _ _ _ _ (hy.choose v) Q hq

theorem sumReads_known (hz : P.Controlled z) (hx : P.Controlled x)
    (hd : ∀ i t, x i t - z i t ∈ M.visible a j)
    (hp : P.Predictable j D y (P.reads j D y)) :
    (P.sumReads j D x y).h (P.sumReads j D z y ⊓ (⊥ : Label U).left V) = 0 := by
  apply Label.h_slice_left
  intro u
  rw [P.sumReads_swap,P.sumReads_swap,P.sumReads_slice,P.sumReads_slice]
  let r i := x i (u i) - z i (u i)
  have hr := hp r (fun i => hd i (u i)) ((hx.sub hz).radius.mono fun i hi => hi _)
  have hl := P.shift_reads_h j D (fun i t => y i t + r i) y (hz.small.choose u) ⊤
    (P.shift_top)
  rw [inf_top_eq,inf_top_eq,hr] at hl
  simpa only [r,add_assoc,sub_add_cancel] using hl

end Setting
end ThreeSensors.Asymp
