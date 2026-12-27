module

public import Foundations

/-! The canonical equations and the rank on a supported cut, (2.6) and (2.7). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors

@[simp] theorem finrank_vec (n : ℕ) : finrank ℝ (Vec n) = n := by
  rw [finrank_euclideanSpace, Fintype.card_fin]

namespace Model
variable (M : Model)

theorem mem_graph_iff {x : Readings M.m} {v : Vec M.s} :
    (x,v) ∈ M.graph ↔ ∃ y : M.X, y.val = x ∧ M.F y = v := by
  simp [graph, LinearMap.mem_range, Prod.ext_iff]

theorem A_sub_B (x : Readings M.m) (v : Vec M.s) :
    M.A x - M.B v = M.graph.mkQ (x,v) := by
  change M.graph.mkQ (x,0) - -M.graph.mkQ (0,v) = _
  rw [sub_neg_eq_add, ← map_add]
  simp

theorem A_eq_B_iff (x : Readings M.m) (v : Vec M.s) :
    M.A x = M.B v ↔ (x,v) ∈ M.graph := by
  rw [← sub_eq_zero, M.A_sub_B]
  exact Submodule.Quotient.mk_eq_zero _

theorem A_val (x : M.X) : M.A x.val = M.B (M.F x) :=
  (M.A_eq_B_iff _ _).mpr ⟨x,rfl⟩

theorem injective_B : Function.Injective M.B := by
  intro v w hvw
  have he : M.A 0 = M.B (v - w) := by rw [map_zero, map_sub, hvw, sub_self]
  obtain ⟨y, hy, hF⟩ := (M.mem_graph_iff).mp ((M.A_eq_B_iff _ _).mp he)
  have hy0 : y = 0 := Subtype.ext hy
  exact sub_eq_zero.mp (hF.symm.trans (hy0 ▸ map_zero M.F : M.F y = 0))

theorem surjective_A_of_surjective (h : Function.Surjective M.F) :
    Function.Surjective M.A := by
  intro z
  obtain ⟨⟨x,v⟩,rfl⟩ := M.graph.mkQ_surjective z
  obtain ⟨y,rfl⟩ := h v
  exact ⟨x - y.val, by rw [map_sub, M.A_val, M.A_sub_B]⟩

theorem ker_D : LinearMap.ker M.D = LinearMap.range M.B :=
  Submodule.ker_mkQ _

theorem D_A_eq_zero_iff (x : Readings M.m) : M.D (M.A x) = 0 ↔ x ∈ M.X := by
  rw [← LinearMap.mem_ker, M.ker_D, LinearMap.mem_range]
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨y,rfl,_⟩ := M.mem_graph_iff.mp ((M.A_eq_B_iff x v).mp hv.symm)
    exact y.property
  · intro hx
    exact ⟨_, (M.A_val ⟨x,hx⟩).symm⟩

theorem ker_DA : LinearMap.ker (M.D.comp M.A) = M.X := by
  ext x
  exact M.D_A_eq_zero_iff x

theorem mem_variations_iff (S : Finset Sensor) (x : M.X) :
    x ∈ M.variations S ↔ ∀ i ∉ S, x.val i = 0 := by
  simp only [variations, Submodule.mem_iInf, LinearMap.mem_ker]
  rfl

@[simp] theorem variations_empty : M.variations ∅ = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  exact Subtype.ext (funext fun i => (M.mem_variations_iff _ x).mp hx i (by simp))

@[simp] theorem variations_univ : M.variations Finset.univ = ⊤ := by
  simp [variations]

@[simp] theorem cutRank_empty : M.cutRank ∅ = 0 := by
  simp [cutRank]

theorem cutRank_univ (h : Function.Surjective M.F) : M.cutRank Finset.univ = M.s := by
  rw [cutRank, M.variations_univ, Submodule.map_top, LinearMap.range_eq_top.mpr h]
  simp

theorem cutRank_le (S : Finset Sensor) : M.cutRank S ≤ M.s :=
  ((M.variations S).map M.F).finrank_le.trans_eq (finrank_vec _)

theorem finrank_U_le (i : Sensor) : finrank ℝ (M.U i) ≤ M.m i :=
  (M.A.comp (LinearMap.single ℝ (fun j => Vec (M.m j)) i)).finrank_range_le.trans_eq
    (finrank_vec _)

/-- Decomposition in ambient coordinates. The separate summands need not be supported. -/
theorem mem_sum_U (S : Finset Sensor) (z : M.EquationSpace) :
    z ∈ (⨆ i ∈ S, M.U i) ↔
      ∃ x : Readings M.m, (∀ i ∉ S, x i = 0) ∧ M.A x = z := by
  let W : Submodule ℝ (Readings M.m) :=
    Submodule.pi (↑S : Set Sensor)ᶜ (fun _ => ⊥)
  constructor
  · intro hz
    have h : (⨆ i ∈ S, M.U i) ≤ W.map M.A := by
      refine iSup_le fun i => iSup_le fun hi => ?_
      rintro _ ⟨u,rfl⟩
      refine ⟨Pi.single i u, ?_, rfl⟩
      apply Submodule.mem_pi.mpr
      intro j hj
      have hji : j ≠ i := fun hji => hj (hji.symm ▸ hi : j ∈ S)
      change (Pi.single i u : Readings M.m) j = 0
      simp [hji]
    obtain ⟨x,hx,he⟩ := h hz
    exact ⟨x,fun i hi => Submodule.mem_pi.mp hx i hi,he⟩
  · rintro ⟨x,hx,rfl⟩
    have hx' : ∑ i ∈ S, Pi.single i (x i) = x := by
      funext j
      rw [Finset.sum_apply, Finset.sum_pi_single]
      split
      · rfl
      · exact (hx j ‹_›).symm
    rw [← hx', map_sum]
    apply Submodule.sum_mem
    intro i hi
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (show M.A (Pi.single i (x i)) ∈ M.U i from ⟨x i,rfl⟩))

theorem map_B_cut (S : Finset Sensor) :
    ((M.variations S).map M.F).map M.B =
      (LinearMap.range M.B ⊓ ⨆ i ∈ S, M.U i) := by
  ext z
  constructor
  · rintro ⟨v,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨_,rfl⟩,(M.mem_sum_U S _).mpr
      ⟨_,(M.mem_variations_iff _ x).mp hx,M.A_val x⟩⟩
  · rintro ⟨⟨v,rfl⟩, hz⟩
    obtain ⟨x,hx,he⟩ := (M.mem_sum_U S _).mp hz
    obtain ⟨y,rfl,rfl⟩ := M.mem_graph_iff.mp ((M.A_eq_B_iff x v).mp he)
    exact ⟨_,⟨y,(M.mem_variations_iff _ _).mpr hx,rfl⟩,rfl⟩

theorem cutRank_eq (S : Finset Sensor) : M.cutRank S =
    finrank ℝ (LinearMap.range M.B ⊓ (⨆ i ∈ S, M.U i) : Submodule ℝ M.EquationSpace) := by
  rw [← M.map_B_cut]
  exact (Submodule.equivMapOfInjective M.B M.injective_B _).finrank_eq

/-- The first isomorphism theorem in arbitrary destination coordinates. -/
def equationEquiv {P : Type*} [AddCommGroup P] [Module ℝ P]
    (T : Readings M.m × Vec M.s →ₗ[ℝ] P)
    (hs : Function.Surjective T) (hk : LinearMap.ker T = M.graph) :
    M.EquationSpace ≃ₗ[ℝ] P :=
  (Submodule.quotEquivOfEq _ _ hk.symm).trans (T.quotKerEquivOfSurjective hs)

theorem equationEquiv_apply {P : Type*} [AddCommGroup P] [Module ℝ P]
    (T : Readings M.m × Vec M.s →ₗ[ℝ] P)
    (hs : Function.Surjective T) (hk : LinearMap.ker T = M.graph)
    (x : Readings M.m) (v : Vec M.s) :
    M.equationEquiv T hs hk (M.A x - M.B v) = T (x,v) := by
  rw [M.A_sub_B]
  rfl

end Model

theorem graphIdentities : Plan.graphIdentities :=
  fun M h => ⟨M.A_eq_B_iff, M.surjective_A_of_surjective h.2.2.2.2.2,
    M.injective_B, M.ker_DA, M.cutRank_eq⟩

theorem changeOfEquations : Plan.changeOfEquations := by
  intro M r T hs hk
  let e := M.equationEquiv T hs hk
  exact ⟨e, M.equationEquiv_apply T hs hk, Submodule.Quotient.equiv _ _ e rfl, fun _ => rfl⟩

end ThreeSensors
