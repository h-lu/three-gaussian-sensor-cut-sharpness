module

public import Solution.TwoSides

/-! The endpoint reports in §8 and the entire upward closure of their segment. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model

variable {M : Model} {o : Order3} {free : Bool} {a : Triple}
  {U V T : Submodule ℝ (Vec M.s)}

theorem Determines.swap (h : M.Determines free o) : M.Determines free o.swap :=
  fun x hx hj hi => h x hx hi hj

theorem Determines.budget (h : M.Determines free o)
    (hu : M.privateTarget o.k o.j free ≤ U) (hv : M.privateTarget o.k o.i free ≤ V)
    (ht : M.sideTarget o.k free ≤ U ⊔ V)
    (hai : (finrank ℝ U : ℝ) ≤ a o.i) (haj : (finrank ℝ V : ℝ) ≤ a o.j)
    (hak : M.sideRate o.k free ≤ a o.k) : a ∈ M.program := by
  obtain ⟨p,q,hp,hq,he⟩ := two_reports (M.reading o.i) (M.reading o.j) M.F h hu hv ht
  let K := o.assemble (D := fun l => Submodule ℝ (Vec (M.m l))) p.ker q.ker
    (M.sideKernel o.k free)
  have hKi : K o.i = p.ker := o.assemble_i _ _ _
  have hKj : K o.j = q.ker := o.assemble_j _ _ _
  have hKk : K o.k = M.sideKernel o.k free := o.assemble_k _ _ _
  have ha : 0 ≤ a := by
    intro l
    rcases o.cases l with rfl|rfl|rfl
    · exact (Nat.cast_nonneg _).trans hai
    · exact (Nat.cast_nonneg _).trans haj
    · exact (M.sideRate_nonneg _ _).trans hak
  refine program_of_kernels ha K ?_ ?_
  · intro l
    rcases o.cases l with rfl|rfl|rfl
    · rw [hKi]
      have h' := p.finrank_range_add_finrank_ker
      rw [finrank_vec] at h'
      rw [← congrArg (Nat.cast : ℕ → ℝ) h',Nat.cast_add]
      exact add_le_add_left ((Nat.cast_le.mpr (Submodule.finrank_mono hp)).trans hai) _
    · rw [hKj]
      have h' := q.finrank_range_add_finrank_ker
      rw [finrank_vec] at h'
      rw [← congrArg (Nat.cast : ℕ → ℝ) h',Nat.cast_add]
      exact add_le_add_left ((Nat.cast_le.mpr (Submodule.finrank_mono hq)).trans haj) _
    · rw [hKk]
      exact (M.sideRate_dim o.k free).trans_le (add_le_add_left hak _)
  · intro x hx
    have hi := hx o.i
    have hj := hx o.j
    have hk := hx o.k
    rw [hKi,LinearMap.mem_ker] at hi
    rw [hKj,LinearMap.mem_ker] at hj
    rw [hKk] at hk
    rw [← he x hk,hi,hj,add_zero]

theorem Determines.left (h : M.Determines free o)
    (ht : M.privateTarget o.k o.j free ⊔ M.privateTarget o.k o.i free ⊔ T = M.sideTarget o.k free)
    (hai : (M.privateRank o.k o.j free : ℝ) + finrank ℝ T ≤ a o.i)
    (haj : (M.privateRank o.k o.i free : ℝ) ≤ a o.j)
    (hak : M.sideRate o.k free ≤ a o.k) : a ∈ M.program := by
  let W := M.privateTarget o.k o.j free
  refine h.budget (U := W ⊔ T) le_sup_left le_rfl ?_ ?_ haj hak
  · rw [← ht,sup_assoc,sup_comm _ T,← sup_assoc]
  · have he := Submodule.finrank_sup_add_finrank_inf_eq W T
    have hl : finrank ℝ ↥(W ⊔ T) ≤ finrank ℝ W + finrank ℝ T := by omega
    exact le_trans (by exact_mod_cast hl) hai

theorem Determines.right (h : M.Determines free o)
    (ht : M.privateTarget o.k o.j free ⊔ M.privateTarget o.k o.i free ⊔ T = M.sideTarget o.k free)
    (hai : (M.privateRank o.k o.j free : ℝ) ≤ a o.i)
    (haj : (M.privateRank o.k o.i free : ℝ) + finrank ℝ T ≤ a o.j)
    (hak : M.sideRate o.k free ≤ a o.k) : a ∈ M.program :=
  h.swap.left (by rw [sup_comm (M.privateTarget o.k o.j free)] at ht; exact ht) haj hai hak

theorem segment (o : Order3) {x y z t : ℝ} (ht : 0 ≤ t)
    (hl : o.budget (x+t) y z ∈ M.program) (hr : o.budget x (y+t) z ∈ M.program)
    (hx : x ≤ a o.i) (hy : y ≤ a o.j) (hz : z ≤ a o.k)
    (hs : x + y + t ≤ a o.i + a o.j) : a ∈ M.program := by
  by_cases he : x + t ≤ a o.i
  · apply program_mono hl
    intro l
    rcases o.cases l with rfl|rfl|rfl <;> simpa only [o.budget_i,o.budget_j,o.budget_k]
  have hp : 0 < t := by linarith
  let r := (a o.i - x) / t
  have h₁ : 0 ≤ r := div_nonneg (sub_nonneg.mpr hx) ht
  have h₂ : r ≤ 1 := (div_le_one hp).mpr (by linarith)
  have heq : r * t = a o.i - x := div_mul_cancel₀ _ hp.ne'
  apply program_mono (M.convex_program hl hr h₁ (sub_nonneg.mpr h₂) (by linarith))
  intro l
  rcases o.cases l with rfl|rfl|rfl <;>
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,o.budget_i,o.budget_j,o.budget_k] <;>
    linarith

theorem Determines.program (h : M.Determines free o)
    (ht : M.privateTarget o.k o.j free ⊔ M.privateTarget o.k o.i free ⊔ T = M.sideTarget o.k free)
    (hai : (M.privateRank o.k o.j free : ℝ) ≤ a o.i)
    (haj : (M.privateRank o.k o.i free : ℝ) ≤ a o.j)
    (hak : M.sideRate o.k free ≤ a o.k)
    (hs : (M.privateRank o.k o.j free : ℝ) + M.privateRank o.k o.i free + finrank ℝ T ≤
      a o.i + a o.j) : a ∈ M.program := by
  apply segment o (Nat.cast_nonneg _) _ _ hai haj hak hs
  · apply h.left ht <;> simp
  · apply h.right ht <;> simp

end ThreeSensors.Model
