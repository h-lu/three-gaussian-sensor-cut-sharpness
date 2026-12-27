module

public import Solution.Pair
public import Solution.Pencil
import Mathlib.Tactic.FinCases

/-! The row presentation of the spectral example, its three graphs and its cuts. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Module
namespace ThreeSensors.Spectral

variable {m : ℕ} (μ : Measure (Vec m × Vec m)) (Γ : End ℝ (Vec m))
local notation "N" => spectralModel μ Γ

def rows : Readings (fun _ => m) × Vec m →ₗ[ℝ] Vec m × Vec m where
  toFun z := (z.1 0 + z.1 1 - z.1 2, z.1 0 + Γ (z.1 1) - z.2)
  map_add' := by
    rintro ⟨x,v⟩ ⟨y,w⟩
    simp only [Prod.mk_add_mk,Pi.add_apply,map_add,Prod.mk.injEq]
    constructor <;> abel
  map_smul' := by
    rintro r ⟨x,v⟩
    simp [smul_add,smul_sub]

theorem rows_surjective : Function.Surjective (rows Γ) := by
  rintro ⟨x,y⟩
  refine ⟨(![0,0,-x],-y),?_⟩
  change (0 + 0 - -x, (0 : Vec m) + Γ 0 - -y) = (x,y)
  simp

theorem rows_kernel : LinearMap.ker (rows Γ) = (N).graph := by
  ext ⟨x,v⟩
  erw [Model.mem_graph_iff,LinearMap.mem_ker]
  change (x 0 + x 1 - x 2, x 0 + Γ (x 1) - v) = ((0 : Vec m),0) ↔ _
  rw [Prod.mk.injEq,sub_eq_zero,sub_eq_zero]
  constructor
  · rintro ⟨hx,hv⟩
    refine ⟨(sumReadings m).rangeRestrict (x 0,x 1),?_,hv⟩
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact hx
  · rintro ⟨⟨_,z,rfl⟩,rfl,rfl⟩
    exact ⟨rfl,rfl⟩

def equiv : (N).EquationSpace ≃ₗ[ℝ] Vec m × Vec m :=
  (N).equationEquiv (rows Γ) (rows_surjective Γ) (rows_kernel μ Γ)

theorem equiv_A (x : Readings (fun _ => m)) :
    equiv μ Γ ((N).A x) = (x 0 + x 1 - x 2,x 0 + Γ (x 1)) := by
  have h := (N).equationEquiv_apply _ (rows_surjective Γ) (rows_kernel μ Γ) x 0
  rw [map_zero,sub_zero] at h
  exact h.trans (Prod.ext rfl (sub_zero _))

theorem equiv_B (v : Vec m) : equiv μ Γ ((N).B v) = (0,v) := by
  have h := (N).equationEquiv_apply _ (rows_surjective Γ) (rows_kernel μ Γ) 0 v
  rw [map_zero,zero_sub,map_neg] at h
  change -(equiv μ Γ ((N).B v)) = ((0 : Vec m) + 0 - 0,(0 : Vec m) + Γ 0 - v) at h
  apply neg_injective
  rw [h]
  simp

def proj : (N).EquationSpace →ₗ[ℝ] Vec m :=
  (LinearMap.fst ℝ (Vec m) (Vec m)).comp (equiv μ Γ).toLinearMap

theorem proj_apply (x : (N).EquationSpace) : proj μ Γ x = (equiv μ Γ x).1 := rfl

theorem ker_proj : LinearMap.ker (proj μ Γ) = LinearMap.range (N).B := by
  ext x
  rw [LinearMap.mem_ker,proj_apply]
  constructor
  · intro h
    exact ⟨(equiv μ Γ x).2,(equiv μ Γ).injective (by rw [equiv_B]; exact Prod.ext h.symm rfl)⟩
  · rintro ⟨v,rfl⟩
    erw [equiv_B]

def matrix (i : Sensor) : End ℝ (Vec m) :=
  ![LinearMap.id,Γ,0] i

@[simp] theorem matrix_zero (v : Vec m) : matrix Γ 0 v = v := rfl
@[simp] theorem matrix_one (v : Vec m) : matrix Γ 1 v = Γ v := rfl
@[simp] theorem matrix_two (v : Vec m) : matrix Γ 2 v = 0 := rfl

theorem equiv_localA (i : Sensor) (v : Vec m) :
    equiv μ Γ ((N).localA i v) =
      (if i = 2 then -v else v,matrix Γ i v) := by
  change equiv μ Γ ((N).A (Pi.single (M := fun _ : Sensor => Vec m) i v)) = _
  erw [equiv_A]
  fin_cases i <;> simp

theorem mem_U (i : Sensor) (z : (N).EquationSpace) :
    z ∈ (N).U i ↔ (equiv μ Γ z).2 = matrix Γ i (proj μ Γ z) := by
  constructor
  · rintro ⟨x,rfl⟩
    change Vec m at x
    change (equiv μ Γ ((N).localA i x)).2 = matrix Γ i (proj μ Γ ((N).localA i x))
    erw [proj_apply,equiv_localA]
    fin_cases i <;> simp
  · intro h
    refine ⟨if i = 2 then -(proj μ Γ z) else proj μ Γ z,?_⟩
    apply (equiv μ Γ).injective
    change equiv μ Γ ((N).localA i _) = _
    erw [equiv_localA]
    apply Prod.ext
    · by_cases hi : i = 2 <;> simp [hi,proj_apply]
    · rw [h]
      fin_cases i <;> simp

theorem proj_U (i : Sensor) : ((N).U i).map (proj μ Γ) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  have he := (equiv μ Γ).apply_symm_apply (x,matrix Γ i x)
  exact ⟨_,(mem_U μ Γ i _).mpr (by rw [proj_apply,he]),congrArg Prod.fst he⟩

theorem rank_D_U (i : Sensor) : finrank ℝ (((N).U i).map (N).D) = m := by
  rw [rank_on_eq ((N).ker_D.trans (ker_proj μ Γ).symm),proj_U,finrank_top,finrank_vec]

theorem dim_U (i : Sensor) : finrank ℝ ((N).U i) = m := by
  have h := (N).rank_D_U i
  rw [rank_D_U] at h
  exact le_antisymm ((N).finrank_U_le i) ((Nat.le_add_right _ _).trans_eq h)

theorem cut_single (i : Sensor) : (N).cutRank {i} = 0 := by
  have h := (N).rank_D_U i
  rw [dim_U,rank_D_U] at h
  omega

variable {Γ}
variable (hg : Function.Bijective Γ)
  (hi : Function.Bijective (Γ - (LinearMap.id : End ℝ (Vec m))))

include hg hi in
theorem matrix_ne {i j : Sensor} (hne : i ≠ j) {v : Vec m}
    (h : matrix Γ i v = matrix Γ j v) : v = 0 := by
  have ht : Γ v = v → v = 0 := by
    intro hv
    apply hi.1
    rw [map_zero,LinearMap.sub_apply,LinearMap.id_apply,hv,sub_self]
  have hz : Γ v = 0 → v = 0 := fun he => hg.1 (he.trans (map_zero Γ).symm)
  fin_cases i <;> fin_cases j <;> simp at hne h <;> first | exact h | exact h.symm | exact ht h | exact ht h.symm | exact hz h | exact hz h.symm

include hg hi in
theorem inf_U {i j : Sensor} (hne : i ≠ j) :
    ((N).U i ⊓ (N).U j : Submodule ℝ (N).EquationSpace) = ⊥ := by
  apply eq_bot_iff.mpr
  rintro x ⟨hx,hy⟩
  change x ∈ (N).U i at hx
  change x ∈ (N).U j at hy
  change x = 0
  rw [mem_U] at hx hy
  have hx' := matrix_ne hg hi hne (hx.symm.trans hy)
  apply (equiv μ Γ).injective
  rw [map_zero]
  exact Prod.ext hx' (hx.trans (by simp [hx']))

include hg hi in
theorem common_zero {S : Block} (hs : 1 < S.val.card) : (N).common S = ⊥ := by
  obtain ⟨i,hei,j,hej,hij⟩ := Finset.one_lt_card.mp hs
  exact eq_bot_iff.mpr ((le_inf ((N).common_le S hei) ((N).common_le S hej)).trans_eq
    (inf_U μ hg hi hij))

include hg hi in
theorem sup_U {i j : Sensor} (hne : i ≠ j) :
    ((N).U i ⊔ (N).U j : Submodule ℝ (N).EquationSpace) = ⊤ := by
  have he := ((N).U i).finrank_sup_add_finrank_inf_eq ((N).U j)
  rw [inf_U μ hg hi hne,finrank_bot,add_zero,dim_U,dim_U] at he
  apply Submodule.eq_top_of_finrank_eq
  rw [(equiv μ Γ).finrank_eq,finrank_prod,finrank_vec]
  exact he

include hg hi in
theorem cut_many {S : Finset Sensor} (hs : 2 ≤ S.card) : (N).cutRank S = m := by
  obtain ⟨i,hei,j,hej,hij⟩ := Finset.one_lt_card.mp hs
  have h (k) (hk : k ∈ S) : (N).U k ≤ ⨆ l ∈ S, (N).U l :=
    le_iSup₂ (f := fun l (_ : l ∈ S) => (N).U l) k hk
  have he : (⨆ l ∈ S, (N).U l) = ⊤ :=
    eq_top_iff.mpr ((sup_U μ hg hi hij).symm.trans_le (sup_le (h i hei) (h j hej)))
  rw [Model.cutRank_eq,he,inf_top_eq,LinearMap.finrank_range_of_inj (N).injective_B,finrank_vec]
  rfl

include hg hi in
theorem cutRank (S : Finset Sensor) : (N).cutRank S = if 2 ≤ S.card then m else 0 := by
  split
  · exact cut_many μ hg hi ‹_›
  · by_cases h : S.card = 0
    · rw [Finset.card_eq_zero.mp h,Model.cutRank_empty]
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
      exact cut_single μ Γ i

end ThreeSensors.Spectral
