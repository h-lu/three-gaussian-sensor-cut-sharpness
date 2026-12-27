module

public import Solution.FiniteProjection
public import Solution.InformationVariation

/-! Two binary carries suffice to recover the first bin from the sum
and the second bin. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD.Bins

variable {p k : ℕ} [Fact p.Prime]

def carries (hk : 0 < k) (a b : ZMod p) : Fin 2 × Fin 2 :=
  (⟨(a.val+b.val)/p,(Nat.div_lt_iff_lt_mul (Fact.out : p.Prime).pos).mpr
    (by have := a.val_lt; have := b.val_lt; omega)⟩,
    ⟨(a.val%k + b.val%k)/k,(Nat.div_lt_iff_lt_mul hk).mpr
      (by have := Nat.mod_lt a.val hk; have := Nat.mod_lt b.val hk; omega)⟩)

theorem carry_eq (hk : 0 < k) {a b c d : ZMod p}
    (he : a+b = c+d) (hb : bin k b = bin k d)
    (hc : carries hk a b = carries hk c d) : bin k a = bin k c := by
  have he' := congrArg ZMod.val he
  rw [ZMod.val_add,ZMod.val_add] at he'
  have h₁ : (a.val+b.val)/p = (c.val+d.val)/p := congrArg (fun x => x.1.val) hc
  have h₂ : (a.val%k+b.val%k)/k = (c.val%k+d.val%k)/k :=
    congrArg (fun x => x.2.val) hc
  have hu := Nat.mod_add_div (a.val+b.val) p
  rw [he',h₁,Nat.mod_add_div] at hu
  have sum (x y : ℕ) : (x+y)/k = (x%k+y%k)/k + (x/k+y/k) := by
    conv_lhs =>
      rw [show x+y = (x%k+y%k) + k*(x/k+y/k) by
        rw [mul_add,add_add_add_comm,Nat.mod_add_div,Nat.mod_add_div]]
    rw [Nat.add_mul_div_left _ _ hk]
  have hi := congrArg (· / k) hu.symm
  change b.val / k = d.val / k at hb
  rw [sum a.val b.val,sum c.val d.val,h₂,hb,add_right_inj,add_left_inj] at hi
  exact hi

variable {I E : Type} [Fintype I] [Nonempty I] [AddCommGroup E]
    (f : I → E) (A : Setoid I) (z : I → ZMod p)

abbrev label (k : ℕ) (z : I → ZMod p) (a : ZMod p) := Setoid.ker (fun i => bin k (a * z i))

theorem range_bound {M : ℕ} (hm : 0 < M) (hp : M ≤ p) (a : ZMod p) :
    h (label (p/M) z a) A ≤ log (2 * (M:ℝ)) := by
  apply h_list
  intro i T _ hd
  rw [exp_log (by positivity)]
  have hi := Finset.card_le_card_of_injOn (s := T) (t := Finset.range (2*M))
    (fun j => bin (p/M) (a * z j)) (fun _ _ => Finset.mem_range.mpr (bin_lt hm hp _))
    (fun _ hj _ hl e => hd _ hj _ hl e)
  rw [Finset.card_range] at hi
  exact_mod_cast hi

theorem carry_bound (hk : 0 < k)
    (hz : ∀ a b c d, f a + f b = f c + f d → z a + z b = z c + z d)
    (a : ZMod p) (L : Setoid (I × I)) :
    h ((label k z a).prod ⊤)
      (Setoid.ker (fun w : I × I => f w.1 + f w.2) ⊓ ((⊤ : Setoid I).prod (label k z a)) ⊓ L)
       ≤ log 4 := by
  apply h_list
  intro i T hs hd
  rw [exp_log (by norm_num)]
  let g (w : I × I) := carries hk (a*z w.1) (a*z w.2)
  have hi : Set.InjOn g T := by
    intro j hj l hl e
    have h := (mem_cell _).mp (hs hj)
    have h' := (mem_cell _).mp (hs hl)
    apply hd _ hj _ hl
    have he : a*z j.1 + a*z j.2 = a*z l.1 + a*z l.2 := by
      rw [← mul_add,← mul_add,hz j.1 j.2 l.1 l.2
        (Eq.trans (Eq.symm h.1.1) h'.1.1)]
    exact ⟨carry_eq hk he (Eq.trans (Eq.symm h.1.2.2) h'.1.2.2) e,trivial⟩
  have he := Finset.card_le_card_of_injOn (t := Finset.univ) g (fun _ _ => Finset.mem_univ _) hi
  norm_num at he
  exact_mod_cast he

end ThreeSensors.FD.Bins
