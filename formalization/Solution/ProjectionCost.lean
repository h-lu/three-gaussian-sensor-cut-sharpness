module

public import Solution.ProjectionCarry

/-! Entropy decrease for an independent sum after both bin indices have
been revealed. The collision probability controls the mean bin mass. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD.Bins

variable {p k M : ℕ} [Fact p.Prime] {I E : Type} [Fintype I] [Nonempty I]
   [AddCommGroup E] (f : I → E) (L : Setoid I) (z : I → ZMod p)

theorem cost (hk : 0 < k)
    (hz : ∀ a b c d, f a + f b = f c + f d → z a + z b = z c + z d)
    (a : ZMod p) :
    let R := label k z a ⊓ L
    let S := Setoid.ker (fun w : I × I => f w.1 + f w.2)
    h S (R.prod R) ≤ h S (L.prod L) - h (label k z a) L + log 4 := by
  intro R S
  let Z := label k z a
  let P := Z.prod (⊤ : Setoid I)
  let Q := (⊤ : Setoid I).prod Z
  let T := L.prod L
  have he : Q ⊓ T = L.prod R := by unfold Q T; rw [inf_prod,top_inf_eq]
  have he' : P ⊓ (Q ⊓ T) = R.prod R := by rw [he]; unfold P; rw [inf_prod,top_inf_eq]
  have hp : h P (Q ⊓ T) = h Z L := by rw [he]; unfold P; rw [h_prod,top_h,add_zero]
  have hn := h_compare S P (Q ⊓ T)
  rw [he',hp,← inf_assoc S Q T] at hn
  have hl := h_mono S (show Q ⊓ T ≤ T from inf_le_right)
  have hc : h P (S ⊓ Q ⊓ T) ≤ log 4 := carry_bound f z hk hz a T
  change _ ≤ h S T - h Z L + log 4
  linarith

omit [Fintype I] [Nonempty I] in
theorem avg_collision (hm : 0 < M) (hp : M ≤ p) (i j : I)
    (he : z i ≠ z j) :
    avg (fun a : ZMod p => if bin (p/M) (a*z i) = bin (p/M) (a*z j)
      then (1 : ℝ) else 0) ≤ 2 / M := by
  have hn := (Fact.out : p.Prime).pos
  rw [avg,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,ZMod.card,
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right M (collisions (Nat.div_pos hp hm) he)).trans
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self p M))

omit [Nonempty I] in
theorem mean_mass (hm : 0 < M) (hp : M ≤ p) (i : I) :
    avg (fun a : ZMod p => size (label (p/M) z a ⊓ L) i) ≤
      size (Setoid.ker z ⊓ L) i + 2 / M * size L i := by
  classical
  let f (j : I) (a : ZMod p) := if bin (p/M) (a*z i) = bin (p/M) (a*z j)
      then (1:ℝ) else 0
  have he (a : ZMod p) : size (label (p/M) z a ⊓ L) i =
      ∑ j ∈ cell L i, f j a := by
    unfold f
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,size]
    congr 2
    ext j
    rw [Finset.mem_filter,mem_cell,mem_cell]
    exact and_comm
  have hx : size (Setoid.ker z ⊓ L) i =
      ∑ j ∈ cell L i, if z i = z j then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,size]
    congr 2
    ext j
    rw [Finset.mem_filter,mem_cell,mem_cell]
    exact and_comm
  rw [avg_congr he,hx]
  have hh : avg (fun a => ∑ j ∈ cell L i, f j a) =
      ∑ j ∈ cell L i, avg (f j) := by
    unfold avg
    rw [Finset.sum_comm,Finset.sum_div]
  rw [hh,show 2 / (M:ℝ) * size L i = ∑ _j ∈ cell L i, (2:ℝ)/M by
    rw [Finset.sum_const,nsmul_eq_mul,size,mul_comm],← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : z i = z j
  · simp only [f,hj,↓reduceIte,avg_const]
    exact le_add_of_nonneg_right (by positivity)
  rw [ite_eq_right hj,zero_add]
  exact avg_collision z hm hp i j hj

end ThreeSensors.FD.Bins
