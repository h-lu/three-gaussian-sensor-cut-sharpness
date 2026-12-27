module

public import Solution.TwoReports

/-! Simultaneous splitting of two subspaces above a common core.
The four additions may have arbitrary dimensions, including zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors
variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {N K : Submodule ℝ E} {H : Sensor → Submodule ℝ E}

theorem enlarge_block (p : Submodule ℝ E → Prop)
    (step : ∀ U R, N ≤ U → U ≤ K → N ≤ R → R ≤ K → U ⊓ R = N →
      (∀ j, R ≤ H j ∨ R ⊓ (U ⊔ H j) ≤ N) → p U → p (U ⊔ R))
    {U V : Submodule ℝ E} (hu : N ≤ U) (hu' : U ≤ K) (hv : N ≤ V) (hv' : V ≤ K)
    (h : ∀ j, V ≤ H j ∨ V ⊓ (U ⊔ H j) ≤ U) (hp : p U) : p (U ⊔ V) := by
  obtain ⟨T,hd,ht⟩ := relative_complement (show U ⊓ V ≤ V from inf_le_right)
  let R := N ⊔ T
  have ht' : T ≤ V := le_sup_right.trans_eq ht
  have hr : R ≤ V := sup_le hv ht'
  have hi : U ⊓ T = ⊥ := by
    rw [← inf_eq_right.mpr ht',← inf_assoc]
    exact hd.eq_bot
  have he : U ⊓ R = N := by
    rw [show R = N ⊔ T from rfl,sup_comm N T,← inf_sup_assoc_of_le _ hu,hi,bot_sup_eq]
  have hh : U ⊔ R = U ⊔ V := by
    rw [show R = N ⊔ T from rfl,← sup_assoc,sup_eq_left.mpr hu]
    exact le_antisymm (sup_le_sup_left ht' _)
      (sup_le le_sup_left (ht.ge.trans (sup_le_sup_right inf_le_left _)))
  rw [← hh]
  refine step U R hu hu' le_sup_left (hr.trans hv') he (fun j => ?_) hp
  rcases h j with hj | hj
  · exact .inl (hr.trans hj)
  · exact .inr (le_trans (le_inf ((inf_le_inf_right _ hr).trans hj) inf_le_left) he.le)

theorem span_two_kernels (p : Submodule ℝ E → Prop)
    (hn : ∀ j, N ≤ H j) (hk : ∀ j, H j ≤ K) (hi : ∃ j, H j = N)
    (start : p N)
    (step : ∀ U R, N ≤ U → U ≤ K → N ≤ R → R ≤ K → U ⊓ R = N →
      (∀ j, R ≤ H j ∨ R ⊓ (U ⊔ H j) ≤ N) → p U → p (U ⊔ R)) : p K := by
  obtain ⟨k,he⟩ := hi
  obtain ⟨o,rfl⟩ := Order3.exists_last k
  let A := H o.i
  let B := H o.j
  have ha : N ≤ A := hn _
  have hb : N ≤ B := hn _
  have h₁ : p (A ⊓ B) := by
    rw [← sup_eq_right.mpr (le_inf ha hb)]
    refine enlarge_block p step le_rfl ((hn o.k).trans (hk o.k)) (le_inf ha hb)
      (inf_le_left.trans (hk o.i)) ?_ start
    intro j
    rcases o.cases j with rfl | rfl | rfl
    · exact .inl inf_le_left
    · exact .inl inf_le_right
    · exact .inr (by rw [he,sup_idem]; exact inf_le_right)
  have h₂ : p A := by
    rw [← sup_eq_right.mpr (show A ⊓ B ≤ A from inf_le_left)]
    refine enlarge_block p step (le_inf ha hb) (inf_le_left.trans (hk o.i)) ha (hk o.i) ?_ h₁
    intro j
    rcases o.cases j with rfl | rfl | rfl
    · exact .inl le_rfl
    · exact .inr (by rw [sup_eq_right.mpr (show A ⊓ B ≤ H o.j from inf_le_right)])
    · exact .inr (by rw [he,sup_eq_left.mpr (le_inf ha hb)]; exact inf_le_right)
  have h₃ : p (A ⊔ B) := by
    refine enlarge_block p step ha (hk _) hb (hk _) ?_ h₂
    intro j
    rcases o.cases j with rfl | rfl | rfl
    · exact .inr (by change B ⊓ (A ⊔ A) ≤ A; rw [sup_idem]; exact inf_le_right)
    · exact .inl le_rfl
    · exact .inr (by rw [he,sup_eq_left.mpr ha]; exact inf_le_right)
  have hl : A ⊔ B ≤ K := sup_le (hk _) (hk _)
  rw [← sup_eq_right.mpr hl]
  refine enlarge_block p step (ha.trans le_sup_left) hl (ha.trans (hk _)) le_rfl ?_ h₃
  intro j
  have hh : H j ≤ A ⊔ B := by
    rcases o.cases j with rfl | rfl | rfl
    · exact le_sup_left
    · exact le_sup_right
    · rw [he]; exact ha.trans le_sup_left
  exact .inr (by rw [sup_eq_left.mpr hh]; exact inf_le_right)

end ThreeSensors
