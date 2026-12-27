module

public import Solution.FiberEntropy

/-! A coding test on each class of the conditioning relation. The test may
depend on the whole sample, including information absent from the word. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD

variable {I : Type} [Fintype I] (P Q L : Setoid I)

def Distinct (T : Finset I) := ∀ i ∈ T, ∀ j ∈ T, P i j → i = j

theorem sum_by_class (g : I → ℝ) :
    ∑ i, (∑ j ∈ cell L i, g j) / size L i = ∑ i, g i := by
  classical
  calc
    _ = ∑ i, ∑ j, if L j i then g j / size L j else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div,cell,Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases e : L i j
      · rw [ite_eq_left e,ite_eq_left (L.symm' e),size_eq _ e]
      · rw [ite_eq_right e,ite_eq_right (fun h => e (L.symm' h))]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_div_cancel₀ _ (size_pos L j).ne'

theorem sum_div_size_le (S : Finset I) (f : I → ℝ) (hn : ∀ i, 0 ≤ f i)
    {C : ℝ} (ht : ∀ T ⊆ S, Distinct P T → ∑ i ∈ T, f i ≤ C) :
    ∑ i ∈ S, f i / size P i ≤ C := by
  classical
  let A := S.image (cell P)
  let part (u : Finset I) := S.filter (fun i => cell P i = u)
  have ex (u : A) : (part u.val).Nonempty := by
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp u.property
    exact ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩
  choose x hx hm using fun u : A => Finset.exists_max_image _ f (ex u)
  have hS (u : A) : x u ∈ S := (Finset.mem_filter.mp (hx u)).1
  have hP (u : A) : cell P (x u) = u.val := (Finset.mem_filter.mp (hx u)).2
  have inj {u v : A} (e : P (x u) (x v)) : u = v := by
    apply Subtype.ext
    rw [← hP,← hP,cell_eq _ e]
  let T := Finset.univ.image x
  have hT : T ⊆ S := by
    intro i hi
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    exact hS u
  have hd : Distinct P T := by
    intro i hi j hj e
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hj
    exact congrArg x (inj e)
  refine le_trans ?_ (ht T hT hd)
  rw [Finset.sum_image (show Function.Injective x from fun _ _ e =>
    inj (e ▸ P.refl' _)).injOn,
    ← Finset.sum_fiberwise_of_maps_to (s := S) (t := A) (g := cell P)
      (fun i hi => Finset.mem_image_of_mem _ hi),← Finset.sum_coe_sort]
  refine Finset.sum_le_sum fun u _ => ?_
  have sub : part u.val ⊆ cell P (x u) := by
    intro j hj
    rw [hP,← (Finset.mem_filter.mp hj).2]
    exact self_cell _ _
  calc
    _ ≤ ∑ _j ∈ part u.val, f (x u) / size P (x u) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [← size_eq _ ((mem_cell _).mp (sub hj))]
      exact div_le_div_of_nonneg_right (hm u j hj) (size_pos _ _).le
    _ = ((part u.val).card : ℝ) / size P (x u) * f (x u) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      ring
    _ ≤ f (x u) := mul_le_of_le_one_left (hn _) ((div_le_one (size_pos _ _)).mpr
      (Nat.cast_le.mpr (Finset.card_le_card sub)))

theorem h_test [Nonempty I] (f : I → ℝ)
    (ht : ∀ i, ∀ T ⊆ cell L i, Distinct P T → ∑ j ∈ T, exp (-f j) ≤ 1) :
    h P L ≤ avg f := by
  let g j := exp (-f j) / size (P ⊓ L) j * size L j
  have sub (i : I) : (∑ j ∈ cell L i, g j) / size L i ≤ 1 := by
    rw [Finset.sum_div]
    have e (j : I) (hj : j ∈ cell L i) :
        g j / size L i = exp (-f j) / size (P ⊓ L) j := by
      unfold g
      rw [size_eq _ ((mem_cell _).mp hj),mul_div_cancel_right₀ _ (size_pos _ _).ne']
    rw [Finset.sum_congr rfl e]
    apply sum_div_size_le _ _ _ (fun j => (exp_pos _).le)
    intro T hT hd
    apply ht i T hT
    exact fun j hj k hk ejk => hd j hj k hk ⟨ejk,L.trans' (L.symm'
      ((mem_cell _).mp (hT hj))) ((mem_cell _).mp (hT hk))⟩
  have he : avg g ≤ 1 := by
    unfold avg
    rw [← sum_by_class L g]
    exact avg_le sub
  have hp (i : I) : info P L i - f i + 1 ≤ g i := by
    apply (add_one_le_exp _).trans_eq
    rw [info,show log (size L i) - log (size (P ⊓ L) i) - f i =
      -f i - log (size (P ⊓ L) i) + log (size L i) by ring,
      exp_add,exp_sub,exp_log (size_pos _ _),exp_log (size_pos _ _)]
  have hle := (avg_mono hp).trans he
  rw [avg_add,avg_const,avg_sub,← h_eq] at hle
  linarith

end ThreeSensors.FD
