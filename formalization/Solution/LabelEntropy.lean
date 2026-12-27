module

public import Solution.Labels

/-! Normalized conditional entropies of labels. All comparisons take place
along the same filter. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
namespace ThreeSensors.Asymp.Label

variable {s : World} {U V : Sample s} (P Q L : Label U)

def h := s.limit (fun i ω => FD.h (P.rel i ω) (L.rel i ω))

def H := P.h ⊤

theorem measurable (i : Stage) : Measurable (fun ω => FD.h (P.rel i ω) (L.rel i ω)) :=
  ((P.meas i).inf (L.meas i) |>.eval FD.H).sub ((L.meas i).eval FD.H)

theorem val : s.Val (fun i ω => FD.h (P.rel i ω) (L.rel i ω)) (P.h L) := by
  obtain ⟨C,hC⟩ := U.bound
  exact World.Val.of_bounded (C := C) (P.measurable L) (fun _ _ => FD.h_nonneg _ _)
    (fun i _ => (FD.h_le _ _).trans (hC i))

theorem val_H : s.Val (fun i ω => FD.H (P.rel i ω)) P.H := by
  have he := val P ⊤
  change s.Val (fun i ω => FD.h (P.rel i ω) ⊤) P.H at he
  simpa only [FD.h_top] using he

theorem nonneg : 0 ≤ P.h L := (val P L).nonneg fun _ _ => FD.h_nonneg _ _
theorem H_nonneg : 0 ≤ P.H := nonneg _ _
theorem h_eq : P.h L = (P ⊓ L).H - L.H :=
  (val P L).eq ((P ⊓ L).val_H.sub L.val_H) (fun _ _ => rfl)

theorem H_anti {P Q : Label U} (hp : P ≤ Q) : Q.H ≤ P.H :=
  Q.val_H.le P.val_H (fun i ω => FD.H_anti (hp i ω))

theorem h_anti {P Q : Label U} (hp : P ≤ Q) : Q.h L ≤ P.h L :=
  (val Q L).le (val P L) (fun i ω => FD.h_anti _ (hp i ω))

theorem h_mono {L Q : Label U} (hl : L ≤ Q) : P.h L ≤ P.h Q :=
  (val P L).le (val P Q) (fun i ω => FD.h_mono _ (hl i ω))

@[simp] theorem h_top : P.h ⊤ = P.H := rfl
@[simp] theorem top_h : (⊤ : Label U).h L = 0 := by rw [h_eq,top_inf_eq,sub_self]
@[simp] theorem H_top : (⊤ : Label U).H = 0 := top_h _
@[simp] theorem self_h : P.h P = 0 := by rw [h_eq,inf_idem,sub_self]

theorem h_zero {P L : Label U} (he : L ≤ P) : P.h L = 0 := by
  rw [h_eq,inf_eq_right.mpr he,sub_self]

theorem h_le_H : P.h L ≤ P.H := h_mono P le_top

theorem chain : (P ⊓ Q).h L = P.h L + Q.h (P ⊓ L) :=
  ((P ⊓ Q).val L).eq ((P.val L).add (Q.val (P ⊓ L))) (fun _ _ => FD.chain _ _ _)

theorem subadd : (P ⊓ Q).h L ≤ P.h L + Q.h L := by
  rw [chain]
  exact add_le_add le_rfl (h_mono _ inf_le_right)

theorem H_subadd : (P ⊓ Q).H ≤ P.H + Q.H := subadd P Q ⊤

theorem h_le_of {P Q L : Label U} (he : P ⊓ L ≤ Q) : Q.h L ≤ P.h L := by
  rw [h_eq,h_eq]
  exact sub_le_sub_right (H_anti (le_inf he inf_le_right)) _

theorem add_eq {P Q L : Label U} (he : P ⊓ L ≤ Q) :
    Q.h L + P.h (Q ⊓ L) = P.h L := by
  rw [← chain,h_eq,h_eq,inf_assoc,inf_eq_right.mpr he]

theorem triangle : P.h L ≤ Q.h L + P.h (Q ⊓ L) := by
  rw [← chain]
  exact h_anti _ inf_le_right

theorem compare : P.h L - P.h (Q ⊓ L) = Q.h L - Q.h (P ⊓ L) := by
  have e := chain P Q L
  rw [inf_comm P Q,chain] at e
  linarith

theorem transfer : P.h L ≤ Q.h L + P.h Q :=
  (triangle P Q L).trans (add_le_add le_rfl (h_mono _ inf_le_left))

theorem H_prod (X : Label V) : (P.prod X).H = P.H + X.H :=
  (P.prod X).val_H.eq (P.val_H.add X.val_H) (fun _ _ => FD.H_prod _ _)

theorem h_prod (X K : Label V) : (P.prod X).h (L.prod K) = P.h L + X.h K :=
  ((P.prod X).val (L.prod K)).eq ((P.val L).add (X.val K)) (fun _ _ => FD.h_prod _ _ _ _)

theorem H_cube (s : World) (d : ℕ) : (⊥ : Label (Sample.cube s d)).H = d := by
  have ht : s.Val (fun i _ => log (Fintype.card (s.Cube d i))) d :=
    World.Val.deterministic (s.cube_tendsto d)
  exact (⊥ : Label (Sample.cube s d)).val_H.eq ht (fun _ _ => FD.H_bot)

theorem ker_inj {E : Type*} {f : ∀ i, U.I i → E} (hf : ∀ i, Function.Injective (f i)) :
    ker f = ⊥ := by
  apply ext
  exact fun i _ _ _ => (hf i).eq_iff

theorem H_controlled {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {f : ∀ i, U.I i → E} (hf : s.Controlled f) : (ker f).H ≤ Module.finrank ℝ E := by
  refine (val (ker f) ⊤).mono (World.Val.scale s (Module.finrank ℝ E)) ?_
  filter_upwards [hf.count] with i hi ω
  exact FD.h_list _ _ fun _ T _ hd => hi T fun _ hx _ hy e => hd _ hx _ hy e

end ThreeSensors.Asymp.Label
