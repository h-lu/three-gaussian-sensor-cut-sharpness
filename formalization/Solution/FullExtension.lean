module

public import Solution.Extension

/-! Finite selection of the kernel experiments and completion of the
converse when at least one quotient reading is injective. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
open Series
variable {M : Model} {a : Triple} {P : Setting M a}

theorem Extension.common_bound {Z : Locals P} (X : Extension Z M.F.ker) :
    ((pack X.W).map M.A).ent + finrank ℝ M.X ≤ (pack X.W).ent + ∑ j, a j := by
  let Y := X.K.map M.X.subtype
  have hy : Y.Below (pack X.W) :=
    below_pack _ fun j => X.local_bound j
  have he : Y.ent = finrank ℝ M.X - ∑ j, a j := by
    have hd := M.F.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr P.valid.2.2.2.2.2,finrank_top,finrank_vec] at hd
    have h : (M.s : ℝ) + finrank ℝ M.F.ker = finrank ℝ M.X := by exact_mod_cast hd
    rw [show Y.ent = X.K.ent from X.K.ent_inj M.X.injective_subtype,X.common_dim,h.symm,add_comm]
  have hz : (Y.map M.A).ent = 0 := by
    apply zero_image
    intro i t
    change M.A (X.K.X i t).val = 0
    rw [M.A_val,LinearMap.mem_ker.mp (X.common_support i t),_root_.map_zero]
  have ht := (pack X.W).lower_sum Y M.A
  rw [hy.eq',hz,he,add_zero] at ht
  linarith only [ht]

theorem Extension.wide {R : Finset (Submodule ℝ M.X)} (L : ∀ j, P.Lists j R)
    (X : Extension (fun j => (L j).Z) M.F.ker) : Wide L X.W := by
  refine ⟨X.stable,X.contains,?_,?_,X.common_bound⟩
  · intro j
    rw [X.dim,Setting.deficit,← M.full_exterior a P.valid P.active_onto]
    ring
  · intro j
    rw [X.exterior]
    exact M.full_exterior a P.valid P.active_onto j

namespace Setting
variable (P)

def Ready (U : Submodule ℝ M.X) : Prop :=
  ∃ S : Finset (Submodule ℝ M.X), (∀ R ∈ S, R ≤ M.F.ker) ∧
    ∀ Z : Locals P, LocalInputs Z → (∀ R ∈ S, Compatible Z R) → Nonempty (Extension Z U)

theorem ready_start : P.Ready (M.core a) := by
  refine ⟨{M.core a},?_,fun Z h hc => h.start (hc _ (Finset.mem_singleton_self _))⟩
  intro R hr
  rw [Finset.mem_singleton.mp hr]
  exact inf_le_left

theorem ready_add {U R : Submodule ℝ M.X} (b : M.Addition a U R) (h : P.Ready U) :
    P.Ready (U ⊔ R) := by
  classical
  obtain ⟨S,hs,h⟩ := h
  refine ⟨insert R S,?_,?_⟩
  · intro T ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact b.right
    · exact hs T ht
  · intro Z hz hc
    obtain ⟨X⟩ := h Z hz (fun _ hr => hc _ (Finset.mem_insert_of_mem hr))
    obtain ⟨T⟩ := hz.lift b.core_right b.right (hc R (Finset.mem_insert_self ..))
    exact X.extend b T

include P in
theorem program_two_kernels (h : ∃ j, M.hidden a j = M.core a) : a ∈ M.program := by
  have hp := span_two_kernels P.Ready (M.core_le_hidden a) (M.hidden_le a)
    h P.ready_start (fun _ _ u v r k e g => P.ready_add ⟨u,v,r,k,e,g⟩)
  obtain ⟨S,hs,he⟩ := hp
  let L := fun j => Classical.choice (P.lists j S hs)
  let Z : Locals P := fun j => (L j).Z
  have hz : LocalInputs Z := ⟨fun j => (L j).stable,fun j => (L j).mem⟩
  obtain ⟨X⟩ := he Z hz (fun _ hr j hj =>
    (L j).absorbs_kernel hr (M.hidden_visible a hj))
  exact (X.wide L).program

end Setting
end ThreeSensors.Asymp
