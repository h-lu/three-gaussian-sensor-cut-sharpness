module

public import Solution.PartitionTest

/-! Basic rules for conditional entropy, including strong subadditivity. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD

variable {I : Type} [Fintype I] (P Q L : Setoid I)

theorem exp_neg_info (i : I) :
    exp (-info P L i) = size (P ⊓ L) i / size L i := by
  rw [info,neg_sub,exp_sub,exp_log (size_pos _ _),exp_log (size_pos _ _)]

theorem sum_info (i : I) {T : Finset I} (hT : T ⊆ cell L i) (hd : Distinct P T) :
    ∑ j ∈ T, exp (-info P L j) ≤ 1 := by
  classical
  have d : (T : Set I).PairwiseDisjoint (cell (P ⊓ L)) := by
    intro j hj k hk hne
    apply Finset.disjoint_left.mpr
    intro t ht ht'
    exact hne (hd j hj k hk (P.trans' ((mem_cell _).mp ht).1
      (P.symm' ((mem_cell _).mp ht').1)))
  have s : T.biUnion (cell (P ⊓ L)) ⊆ cell L i := by
    intro t ht
    obtain ⟨j,hj,he⟩ := Finset.mem_biUnion.mp ht
    exact (mem_cell _).mpr (L.trans' ((mem_cell _).mp (hT hj)) ((mem_cell _).mp he).2)
  calc
    _ = ∑ j ∈ T, size (P ⊓ L) j / size L i := by
      exact Finset.sum_congr rfl fun j hj => by
        rw [exp_neg_info,size_eq _ ((mem_cell _).mp (hT hj))]
    _ ≤ 1 := by
      rw [← Finset.sum_div,div_le_one (size_pos _ _)]
      simp only [size,← Nat.cast_sum,← Finset.card_biUnion d]
      exact Nat.cast_le.mpr (Finset.card_le_card s)

section
variable [Nonempty I]

theorem h_mono {L Q : Setoid I} (hl : L ≤ Q) : h P L ≤ h P Q := by
  rw [h_eq P Q]
  exact h_test P L _ fun i _ ht => sum_info P Q i (ht.trans (cell_le hl i))

theorem h_le_H : h P L ≤ H P := (h_mono P (show L ≤ ⊤ from le_top)).trans_eq (h_top P)

theorem h_subadd : h (P ⊓ Q) L ≤ h P L + h Q L := by
  rw [chain]
  exact add_le_add le_rfl (h_mono _ inf_le_right)

theorem H_subadd : H (P ⊓ Q) ≤ H P + H Q := by
  simpa using h_subadd P Q ⊤

end

theorem h_le_of {P Q L : Setoid I} (he : P ⊓ L ≤ Q) : h Q L ≤ h P L :=
  sub_le_sub_right (H_anti (le_inf he (show P ⊓ L ≤ L from inf_le_right))) _

theorem h_add_eq {P R L : Setoid I} (he : P ⊓ L ≤ R) :
    h R L + h P (R ⊓ L) = h P L := by
  rw [← chain]
  exact h_congr _ (by rw [inf_assoc,inf_eq_right.mpr he])

theorem h_triangle : h P L ≤ h Q L + h P (Q ⊓ L) := by
  rw [← chain]
  exact h_anti _ inf_le_right

theorem h_compare : h P L - h P (Q ⊓ L) = h Q L - h Q (P ⊓ L) := by
  have e := chain P Q L
  rw [inf_comm P Q,chain] at e
  linarith

theorem h_drop (P Q L : Setoid I) : h P L - h P (Q ⊓ L) ≤ h Q L :=
  (h_compare P Q L).le.trans (sub_le_self _ (h_nonneg _ _))

end ThreeSensors.FD
