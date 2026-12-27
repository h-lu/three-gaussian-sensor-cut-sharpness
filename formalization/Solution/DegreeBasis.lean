module

public import Solution.DegreeSpaces

/-! Simultaneous clearing of the denominators in rational coordinates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors

theorem common_denominator {I : Type} [Fintype I] (a : I → ℚ) :
    ∃ N : ℕ, 0 < N ∧ ∃ z : I → ℤ, ∀ i, (z i : ℚ) = N * a i := by
  classical
  let N := ∏ i, (a i).den
  have hn : 0 < N := Finset.prod_pos fun i _ => (a i).den_pos
  have hd (i : I) : (a i).den ∣ N :=
    Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  choose k hk using hd
  refine ⟨N,hn,fun i => ↑(k i) * (a i).num,fun i => ?_⟩
  have he : ((a i).num : ℚ) = (a i).den * a i := by
    rw [mul_comm,← div_eq_iff (show ((a i).den : ℚ) ≠ 0 by exact_mod_cast (a i).den_ne_zero),
      Rat.num_div_den]
  rw [hk i,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,he]
  ring

theorem bounded_integer {I : Type} [Finite I] (z : I → ℤ) :
    ∃ B : ℕ, ∀ i, |z i| ≤ (B : ℤ) := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun i => (z i).natAbs)
  exact ⟨B,fun i => by simpa using Int.ofNat_le.mpr (hB (Set.mem_range_self i))⟩

namespace Degrees

structure Frame (S : Finset ℝ) (d e : ℕ) where
  u : Fin d → ℝ
  v : Fin e → ℝ
  z : S → Fin d → Fin e → ℤ
  B : ℕ
  bound : ∀ c i j, |z c i j| ≤ (B:ℤ)
  independent : LinearIndependent ℚ u
  action : ∀ c i, c.val * u i = ∑ j, (z c i j : ℝ) * v j

theorem frame_of_action {S : Finset ℝ} (P Q : Submodule ℚ ℝ)
    [FiniteDimensional ℚ P] [FiniteDimensional ℚ Q]
    (h : ∀ c : S, ∀ x ∈ P, c.val * x ∈ Q) :
    Nonempty (Frame S (finrank ℚ P) (finrank ℚ Q)) := by
  let d := finrank ℚ P
  let e := finrank ℚ Q
  let u := Module.finBasis ℚ P
  let v := Module.finBasis ℚ Q
  let x (c : S) (i : Fin d) : Q :=
    ⟨c.val * (u i).val,h c _ (u i).property⟩
  let a (w : S × Fin d × Fin e) := v.repr (x w.1 w.2.1) w.2.2
  obtain ⟨N,hN,z,hz⟩ := common_denominator a
  obtain ⟨B,hB⟩ := bounded_integer z
  refine ⟨fun i => (u i).val,fun j => (v j).val / N,fun c i j => z (c,i,j),B,
    fun c i j => hB (c,i,j),u.linearIndependent.map' P.subtype P.ker_subtype,?_⟩
  intro c i
  have he : (∑ j, (v.repr (x c i) j : ℝ) * (v j).val) = c.val * (u i).val := by
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Rat.smul_def] using
      congrArg Subtype.val (v.sum_repr (x c i))
  refine he.symm.trans (Finset.sum_congr rfl (fun j _ => ?_))
  have hz' : (z (c,i,j) : ℝ) = N * (v.repr (x c i) j : ℝ) := by
    simpa [a] using congrArg (Rat.cast : ℚ → ℝ) (hz (c,i,j))
  rw [hz']
  field_simp

theorem exists_frame (S : Finset ℝ) {r : ℝ} (hr : 1 < r) :
    ∃ d e : ℕ, 0 < d ∧ (e:ℝ) ≤ r*d ∧ Nonempty (Frame S d e) := by
  obtain ⟨k,hk⟩ := slow S hr
  exact ⟨_,_,positive S k,hk,frame_of_action _ _ (fun c _ hx => mul_mem S k c hx)⟩

end Degrees
end ThreeSensors
