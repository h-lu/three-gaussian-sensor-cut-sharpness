module

public import Solution.LabelEntropy

/-! Combining finitely many labels on one sample. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Asymp.Label
variable {s : World} {U : Sample s} {J : Type} (P : J → Label U) (L : Label U)

def bundle (S : Finset J) := S.inf P

theorem bundle_le {S : Finset J} {j : J} (hj : j ∈ S) : bundle P S ≤ P j :=
  Finset.inf_le hj

theorem le_bundle {T : Label U} {S : Finset J} (h : ∀ j ∈ S, T ≤ P j) :
    T ≤ bundle P S := Finset.le_inf h

theorem bundle_rel (S : Finset J) (i : Stage) (ω : s.Ω) (a b : U.I i) :
    (bundle P S).rel i ω a b ↔ ∀ j ∈ S, (P j).rel i ω a b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [bundle,Finset.inf_empty]
    exact ⟨fun _ _ h => (Finset.notMem_empty _ h).elim,fun _ => trivial⟩
  | @insert j S hj ih =>
    rw [bundle,Finset.inf_insert,Finset.forall_mem_insert]
    exact and_congr Iff.rfl ih

theorem bundle_subadd (S : Finset J) : (bundle P S).h L ≤ ∑ j ∈ S, (P j).h L := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bundle]
  | @insert j S hj ih =>
    rw [bundle,Finset.inf_insert,Finset.sum_insert hj]
    exact (subadd _ _ _).trans (add_le_add le_rfl ih)

theorem bundle_bound (S : Finset J) {r : J → ℝ} (h : ∀ j ∈ S, (P j).H ≤ r j) :
    (bundle P S).h L ≤ ∑ j ∈ S, r j :=
  (bundle_subadd P L S).trans (Finset.sum_le_sum fun j hj => ((P j).h_le_H L).trans (h j hj))

theorem bundle_union [DecidableEq J] (S T : Finset J) :
    bundle P (S ∪ T) = bundle P S ⊓ bundle P T := Finset.inf_union

theorem bundle_empty : bundle P ∅ = ⊤ := Finset.inf_empty
@[simp] theorem bundle_singleton (j : J) : bundle P {j} = P j := Finset.inf_singleton

variable [Fintype J] [DecidableEq J]

theorem bundle_compl (S : Finset J) :
    bundle P Finset.univ = bundle P S ⊓ bundle P Sᶜ := by
  rw [← bundle_union,Finset.union_compl]

theorem tight_cover {r : J → ℝ} (h : ∀ j, (P j).H ≤ r j)
    (ht : ∀ j, ∃ S : Finset J, j ∈ S ∧
      ∑ i ∈ S, r i ≤ (bundle P S).h (bundle P Sᶜ ⊓ L)) (T : Finset J) :
    (bundle P T).h L = ∑ j ∈ T, r j := by
  have h₁ (j : J) : r j ≤ (P j).h (bundle P {j}ᶜ ⊓ L) := by
    obtain ⟨S,hj,hs⟩ := ht j
    have he : bundle P S = bundle P (S.erase j) ⊓ P j := by
      rw [inf_comm,bundle,bundle,← Finset.inf_insert,Finset.insert_erase hj]
    have hf : bundle P (S.erase j) ⊓ bundle P Sᶜ = bundle P {j}ᶜ := by
      rw [← bundle_union]
      congr 1
      ext x
      by_cases e : x = j
      · simp [e,hj]
      · simp [e,or_not]
    rw [he,chain,← inf_assoc _ (bundle P Sᶜ),hf,
      ← Finset.sum_erase_add _ _ hj] at hs
    linarith only [hs,bundle_bound P (bundle P Sᶜ ⊓ L) (S.erase j) (fun i _ => h i)]
  induction T using Finset.induction_on with
  | empty => simp [bundle]
  | @insert j T hj ih =>
    have he : bundle P {j}ᶜ ≤ bundle P T :=
      le_bundle _ (fun i hi => bundle_le _ (by simp; exact fun e => hj (e ▸ hi)))
    rw [bundle,Finset.inf_insert,inf_comm,chain,Finset.sum_insert hj,add_comm (r j)]
    exact congrArg₂ (· + ·) ih (le_antisymm (((P j).h_le_H _).trans (h j))
      ((h₁ j).trans (h_mono _ (inf_le_inf_right _ he))))

end ThreeSensors.Asymp.Label
