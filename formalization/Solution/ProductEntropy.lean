module

public import Solution.Fano

/-! Independent products, coordinate changes and deterministic observations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD

variable {I J : Type} [Fintype I] [Fintype J]

theorem size_prod (P : Setoid I) (Q : Setoid J) (w : I × J) :
    size (P.prod Q) w = size P w.1 * size Q w.2 := by
  have he : cell (P.prod Q) w = cell P w.1 ×ˢ cell Q w.2 := by
    ext i
    simp only [mem_cell,Finset.mem_product]
    rfl
  rw [size,he,Finset.card_product,Nat.cast_mul]
  rfl

theorem size_equiv (P : Setoid I) (Q : Setoid J) (e : I ≃ J)
    (he : ∀ i j, P i j ↔ Q (e i) (e j)) (i : I) :
    size P i = size Q (e i) := by
  unfold size
  congr 1
  refine Finset.card_bij' (fun j _ => e j) (fun j _ => e.symm j) ?_ ?_ ?_ ?_
  · intro j hj
    rwa [mem_cell,← he,← mem_cell]
  · intro j hj
    rwa [mem_cell,he,Equiv.apply_symm_apply,← mem_cell]
  · exact fun j _ => e.symm_apply_apply _
  · exact fun j _ => e.apply_symm_apply _

theorem H_equiv (P : Setoid I) (Q : Setoid J) (e : I ≃ J)
    (he : ∀ i j, P i j ↔ Q (e i) (e j)) : H P = H Q := by
  unfold H
  rw [Fintype.card_congr e]
  exact congrArg _ (avg_equiv e _ _ (fun i => congrArg log (size_equiv _ _ e he i)))

theorem h_equiv {P L : Setoid I} {Q K : Setoid J} (e : I ≃ J)
    (he : ∀ i j, P i j ↔ Q (e i) (e j)) (hl : ∀ i j, L i j ↔ K (e i) (e j)) :
    h P L = h Q K := by
  rw [h,h,H_equiv L K e hl,H_equiv (P ⊓ L) (Q ⊓ K) e
    (fun i j => and_congr (he i j) (hl i j))]

omit [Fintype I] [Fintype J] in
theorem inf_prod (P L : Setoid I) (Q K : Setoid J) :
    P.prod Q ⊓ L.prod K = (P ⊓ L).prod (Q ⊓ K) :=
  Setoid.ext fun _ _ => and_and_and_comm

omit [Fintype I] in
theorem ker_pair {α β : Type*} (f : I → α) (g : I → β) :
    Setoid.ker (fun i => (f i,g i)) = Setoid.ker f ⊓ Setoid.ker g :=
  Setoid.ext fun _ _ => Prod.mk.injEq .. |>.to_iff

omit [Fintype I] [Fintype J] in
theorem ker_prod {α β : Type*} (f : I → α) (g : J → β) :
    Setoid.ker (fun i : I × J => (f i.1,g i.2)) = (Setoid.ker f).prod (Setoid.ker g) :=
  Setoid.ext fun _ _ => Prod.mk.injEq .. |>.to_iff

omit [Fintype I] [Fintype J] in
theorem ker_fst {α : Type*} (f : I → α) :
    Setoid.ker (fun i : I × J => f i.1) = (Setoid.ker f).prod ⊤ :=
  Setoid.ext fun _ _ => ⟨fun h => ⟨h,trivial⟩,And.left⟩

omit [Fintype I] [Fintype J] in
theorem ker_snd {α : Type*} (g : J → α) :
    Setoid.ker (fun i : I × J => g i.2) = (⊤ : Setoid I).prod (Setoid.ker g) :=
  Setoid.ext fun _ _ => ⟨fun h => ⟨trivial,h⟩,And.right⟩

variable [Nonempty I] [Nonempty J]

theorem H_prod (P : Setoid I) (Q : Setoid J) : H (P.prod Q) = H P + H Q := by
  simp only [H,Fintype.card_prod,Nat.cast_mul,size_prod,
    log_mul (size_pos _ _).ne' (size_pos _ _).ne',
    log_mul (show (Fintype.card I : ℝ) ≠ 0 by positivity)
      (show (Fintype.card J : ℝ) ≠ 0 by positivity)]
  rw [avg_prod]
  simp only [avg_add,avg_const]
  ring

theorem h_prod (P L : Setoid I) (Q K : Setoid J) :
    h (P.prod Q) (L.prod K) = h P L + h Q K := by
  rw [h,inf_prod,H_prod,H_prod,h,h]
  ring

theorem h_fst {α : Type*} (f : I → α) (L : Setoid I) (K : Setoid J) :
    h (Setoid.ker (fun i : I × J => f i.1)) (L.prod K) = h (Setoid.ker f) L := by
  rw [ker_fst,h_prod,top_h,add_zero]

theorem h_snd {α : Type*} (g : J → α) (L : Setoid I) (K : Setoid J) :
    h (Setoid.ker (fun i : I × J => g i.2)) (L.prod K) = h (Setoid.ker g) K := by
  rw [ker_snd,h_prod,top_h,zero_add]

end ThreeSensors.FD
