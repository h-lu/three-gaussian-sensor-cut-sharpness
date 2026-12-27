module

public import Solution.DegreeBasis
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Submodule.Union

/-! Project a finite set of values into a sufficiently large prime field.
Equal sums are preserved and unequal single values remain distinct. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FD

variable {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]

theorem finite_projection (f : I → E) (M : ℕ) :
    ∃ p : ℕ, M ≤ p ∧ p.Prime ∧ ∃ g : I → ZMod p,
      (∀ i j, g i = g j ↔ f i = f j) ∧
      ∀ a b c d, f a + f b = f c + f d → g a + g b = g c + g d := by
  classical
  let := Module.compHom E (algebraMap ℚ ℝ)
  let D := {z : I × I // f z.1 ≠ f z.2}
  obtain ⟨u,hu⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun z : D => f z.val.1 - f z.val.2) (fun z => sub_ne_zero.mpr z.property)
  obtain ⟨N,hN,z,hz⟩ := common_denominator (fun i => u (f i))
  obtain ⟨B,hB⟩ := bounded_integer (fun a : I × I => z a.1 - z a.2)
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (M+B+1)
  refine ⟨p,by omega,hq,fun i => (z i : ZMod p),fun i j => ?_,?_⟩
  · have he : (z i : ZMod p) = z j ↔ z i = z j := by
      refine ⟨fun e => ?_,fun e => congrArg _ e⟩
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp e
      have hl : |z j - z i| ≤ (B:ℤ) := hB (j,i)
      exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast,← Int.ofNat_lt,Int.natCast_natAbs]; omega))).symm
    rw [he,← Int.cast_inj (α := ℚ),hz,hz,mul_right_inj' (by positivity : (N:ℚ) ≠ 0)]
    refine ⟨fun e => ?_,congrArg u⟩
    by_contra h
    exact hu ⟨(i,j),h⟩ ((map_sub u _ _).trans (sub_eq_zero.mpr e))
  intro a b c d h
  have he : z a + z b = z c + z d := by
    rw [← Int.cast_inj (α := ℚ),Int.cast_add,Int.cast_add,hz,hz,hz,hz,
      ← mul_add,← mul_add,← map_add,← map_add,h]
  simp only [← Int.cast_add,he]

namespace Bins
variable {p M k : ℕ} [Fact p.Prime]

def bin (k : ℕ) (x : ZMod p) := x.val / k

theorem bin_lt (hm : 0 < M) (hp : M ≤ p) (x : ZMod p) : bin (p/M) x < 2*M := by
  have hk : 0 < p/M := Nat.div_pos hp hm
  rw [bin,Nat.div_lt_iff_lt_mul hk]
  have he := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (p/M))
  have hf := Nat.mul_le_mul_right M hk
  nlinarith [x.val_lt]

omit [Fact p.Prime] in
theorem close (hk : 0 < k) {x y : ZMod p} (he : bin k x = bin k y) :
    x.val < y.val + k := by
  have h : x.val / k = y.val / k := he
  have hu := Nat.mod_add_div x.val k
  rw [h] at hu
  have hv := Nat.mod_add_div y.val k
  have := Nat.mod_lt x.val hk
  omega

theorem collisions (hk : 0 < k) {x y : ZMod p} (hne : x ≠ y) :
    (Finset.univ.filter (fun a : ZMod p => bin k (a*x) = bin k (a*y))).card ≤ 2*k := by
  let T := (Finset.range k).image (fun n : ℕ => (n : ZMod p))
  let U := T ∪ T.image Neg.neg
  have hu : U.card ≤ 2*k := by
    have ht : T.card ≤ k := Finset.card_image_le.trans_eq (Finset.card_range k)
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add ht
      (Finset.card_image_le.trans ht)).trans_eq (two_mul k).symm)
  have mem {a b : ZMod p} (h : b.val ≤ a.val) (e : bin k a = bin k b) : a-b ∈ T := by
    refine Finset.mem_image.mpr ⟨(a-b).val,Finset.mem_range.mpr ?_,ZMod.natCast_zmod_val _⟩
    rw [ZMod.val_sub h]
    have := close hk e
    omega
  apply le_trans _ hu
  apply Finset.card_le_card_of_injOn (fun a => a * (x-y)) _ (fun _ _ _ _ =>
    mul_right_cancel₀ (sub_ne_zero.mpr hne))
  intro a ha
  have e := (Finset.mem_filter.mp ha).2
  change a * (x-y) ∈ U
  rw [mul_sub]
  rcases le_total (a*y).val (a*x).val with h|h
  · exact Finset.mem_union_left _ (mem h e)
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,mem h e.symm,neg_sub _ _⟩)

end Bins
end ThreeSensors.FD
