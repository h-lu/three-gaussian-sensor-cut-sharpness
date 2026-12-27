module

public import Solution.BinEntropy

/-! A finite refinement that retains a given coordinate. All estimates
hold for the chosen partition, including the cost on a fresh sum. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD

variable {I E : Type} [Fintype I] [Nonempty I] [AddCommGroup E]

abbrev sumRel (f : I → E) :=
  Setoid.ker (fun w : I × I => f w.1 + f w.2)

def instability (f : I → E) (L : Setoid I) :=
  h (sumRel f) (L.prod L) - h (Setoid.ker f) L

def penalty (f : I → E) (L : Setoid I) :=
  log 3 + (2 * instability f L + 4 * log 2)

structure Retains (f : I → E) (L S R : Setoid I) : Prop where
  finer : R ≤ L
  resolves : h (Setoid.ker f) (S ⊓ R) ≤ penalty f (S ⊓ L)
  retains : h S L ≤ h S R + penalty f (S ⊓ L) + log 4
  sum : instability f R ≤ instability f L + log 4

variable [Module ℝ E]

theorem thin_partition (f : I → E) (L S : Setoid I) (hs : Setoid.ker f ≤ S) :
    ∃ R : Setoid I, Retains f L S R := by
  let P := Setoid.ker f
  let c := h P (S ⊓ L)
  let M := ⌈exp c⌉₊
  have hm : 0 < M := Nat.ceil_pos.mpr (exp_pos _)
  obtain ⟨p,hp,hp',z,hz,he⟩ := finite_projection f M
  let : Fact p.Prime := ⟨hp'⟩
  have hz' : Setoid.ker z = P := Setoid.ext hz
  obtain ⟨a,ha⟩ := Bins.choose_bin z (S ⊓ L) hm hp (by rw [hz']; exact Nat.le_ceil _)
  let Q := Bins.label (p/M) z a
  let R := Q ⊓ L
  have hq : P ≤ Q := by
    intro i j hij
    exact congrArg (fun x => Bins.bin (p/M) (a*x)) ((hz i j).mpr hij)
  have hu : h Q L ≤ c + log 4 := by
    apply (Bins.range_bound L z hm hp a).trans
    rw [← exp_le_exp,exp_log (by positivity),exp_add,exp_log (by norm_num)]
    have hc : 1 ≤ exp c := one_le_exp_iff.mpr (h_nonneg _ _)
    linarith [show (M:ℝ) < exp c + 1 from Nat.ceil_lt_add_one (exp_pos _).le]
  have hr : h P (S ⊓ R) ≤ penalty f (S ⊓ L) := by
    rw [hz'] at ha
    change h P (S ⊓ (Q ⊓ L)) ≤ _
    rw [inf_left_comm S Q]
    exact ha.trans (add_le_add le_rfl (Draw.concentration f _))
  have hq' : h Q L + h P R = h P L := h_add_eq (inf_le_left.trans hq)
  refine ⟨R,inf_le_right,hr,?_,?_⟩
  · have hs' : h S L + c = h P L := h_add_eq (inf_le_left.trans hs)
    have he' : h S R + h P (S ⊓ R) = h P R := h_add_eq (inf_le_left.trans hs)
    linarith only [hq',hu,hs',he',hr]
  have ht : h (sumRel f) (R.prod R) ≤ h (sumRel f) (L.prod L) - h Q L + log 4 :=
    Bins.cost f L z (Nat.div_pos hp hm) he a
  change h (sumRel f) (R.prod R) - h P R ≤ h (sumRel f) (L.prod L) - h P L + log 4
  linarith

end ThreeSensors.FD
