module

public import Solution.Program

/-! Compactness of the set of rank witnesses, including zero weights.
The minimum on rational lines is attained for each collection separately. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model
variable (M : Model)

theorem least_line (J : Finset Block) :
    ∃ E : Plane, finrank ℚ E = 1 ∧
      ∀ E' : Plane, finrank ℚ E' = 1 → M.quotientRank J E ≤ M.quotientRank J E' := by
  let S := {n : ℕ | ∃ E : Plane, finrank ℚ E = 1 ∧ M.quotientRank J E = n}
  have hs : S.Nonempty := ⟨_,vertical,dim_vertical,rfl⟩
  obtain ⟨E,hE,hr⟩ := Nat.sInf_mem hs
  exact ⟨E,hE,fun E' hE' => hr.trans_le (Nat.sInf_le (s := S) ⟨E',hE',rfl⟩)⟩

/-- One minimizing rational subspace in each dimension. -/
def testPlane (J : Finset Block) (k : Fin 3) : Plane :=
  if k = 0 then ⊥ else if k = 1 then (M.least_line J).choose else ⊤

theorem testPlane_le (J : Finset Block) (E : Plane) :
    ∃ k, finrank ℚ (M.testPlane J k) = finrank ℚ E ∧
      M.quotientRank J (M.testPlane J k) ≤ M.quotientRank J E := by
  by_cases he : finrank ℚ E = 1
  · obtain ⟨h,h'⟩ := (M.least_line J).choose_spec
    exact ⟨1,h.trans he.symm,h' E he⟩
  rcases plane_cases E with rfl | ⟨t,rfl⟩ | rfl | rfl
  · exact ⟨0,rfl,le_rfl⟩
  · exact (he (dim_slope t)).elim
  · exact (he dim_vertical).elim
  · exact ⟨2,rfl,le_rfl⟩

theorem admissible_test {z : Block → ℝ} {s : ℝ} :
    M.Admissible z s ↔ 0 ≤ z ∧ 0 ≤ s ∧
      ∀ J k, (finrank ℚ (M.testPlane J k) : ℝ) * s + ∑ S ∈ J, z S ≤
        (M.quotientRank J (M.testPlane J k) : ℝ) := by
  refine ⟨fun h => ⟨h.ordinary,h.star,fun J k => h.rank J _⟩,fun ⟨hz,hs,h⟩ => ⟨hz,hs,?_⟩⟩
  intro J E
  obtain ⟨k,hk,hle⟩ := M.testPlane_le J E
  rw [← hk]
  exact (h J k).trans (Nat.cast_le.mpr hle)

abbrev WeightSpace := (Block → ℝ) × ℝ

def witnesses : Set WeightSpace := {w | M.Admissible w.1 w.2}

theorem closed_witnesses : IsClosed M.witnesses := by
  simp only [witnesses,admissible_test,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun J =>
      isClosed_iInter fun k => isClosed_le ?_ continuous_const))
  fun_prop

theorem compact_witnesses : IsCompact M.witnesses := by
  let R := (M.quotientRank Finset.univ ⊤ : ℝ)
  refine (isCompact_Icc (a := (0 : WeightSpace)) (b := (fun _ => R,R))).of_isClosed_subset
    M.closed_witnesses ?_
  rintro ⟨z,s⟩ (h : M.Admissible z s)
  have he := h.rank Finset.univ ⊤
  rw [dim_plane] at he
  change (↑(2 : ℕ) : ℝ) * s + ∑ S, z S ≤ R at he
  push_cast at he
  have hz : 0 ≤ ∑ S, z S := Finset.sum_nonneg fun S _ => h.ordinary S
  have hs := h.star
  refine ⟨⟨h.ordinary,hs⟩,fun S => ?_,show s ≤ R by linarith⟩
  exact (Finset.single_le_sum (f := z) (fun S _ => h.ordinary S) (Finset.mem_univ S)).trans
    (show ∑ S, z S ≤ R by linarith)

theorem closed_program : IsClosed M.program := by
  let W := ↥M.witnesses
  have : CompactSpace W := isCompact_iff_compactSpace.mp M.compact_witnesses
  let G := {x : Triple × W | 0 ≤ x.1 ∧ M.Demand x.1 x.2.val.1 x.2.val.2}
  have he : M.program = Prod.fst '' G := by
    ext a
    rw [mem_program_iff]
    exact ⟨fun ⟨hn,z,s,h,hD⟩ => ⟨(a,⟨(z,s),h⟩),⟨hn,hD⟩,rfl⟩,by
      rintro ⟨⟨a,w⟩,⟨hn,hD⟩,rfl⟩
      exact ⟨hn,_,_,w.property,hD⟩⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  simp only [G,Demand,Set.ofPred_and,Set.ofPred_forall]
  refine (isClosed_le continuous_const continuous_fst).inter
    (isClosed_iInter fun i => isClosed_le (by fun_prop) ?_)
  unfold W
  unfold incident
  simp only [← Finset.sum_filter]
  fun_prop

end ThreeSensors.Model
