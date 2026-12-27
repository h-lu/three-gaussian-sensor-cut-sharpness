module

public import Solution.PairLimit
public import Solution.Pair
import Mathlib.Tactic.FinCases

/-! The rational coefficient for each possible position of the small
budget, using one complement of the entire real eigenspace. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module MeasureTheory
namespace ThreeSensors.Spectral
variable {m d l : ℕ} (μ : Measure (Vec m × Vec m)) {Γ : End ℝ (Vec m)}
local notation "N" => spectralModel μ Γ

theorem eigen_split (Γ : End ℝ (Vec m)) (t : ℚ) :
    ∃ l : ℕ, multiplicity Γ t + l = m ∧
      ∃ e : PairMesh.Space (multiplicity Γ t) l ≃ₗ[ℝ] Vec m,
      ∀ x, Γ (e (x,0)) = (t : ℝ) • e (x,0) := by
  let P := LinearMap.ker (Γ - (t:ℝ) • LinearMap.id)
  obtain ⟨Q,hq⟩ := P.exists_isCompl
  let e := ((coordEquiv P).prodCongr (coordEquiv Q)).trans (P.prodEquivOfIsCompl Q hq)
  refine ⟨finrank ℝ Q, (Submodule.finrank_add_eq_of_isCompl hq).trans (finrank_vec _),e,?_⟩
  intro x
  have he : e (x,0) ∈ P := by
    change ((coordEquiv P x : P) : Vec m) + ((coordEquiv Q 0 : Q) : Vec m) ∈ P
    simp
  exact sub_eq_zero.mp (show Γ _ - (t : ℝ) • e (x,0) = 0 from he)

theorem eigen_inverse {A : End ℝ (Vec m)} (ha : Function.Injective A)
    {t : ℝ} {x : Vec m} (he : A x = t • x) : t⁻¹ • A x = x := by
  by_cases ht : t = 0
  · rw [ht,zero_smul] at he
    rw [ha (he.trans (map_zero A).symm)]
    simp
  rw [he,inv_smul_smul₀ ht]

def last0 : Order3 := ⟨2,1,0,by decide,by decide,by decide⟩
def last1 : Order3 := ⟨2,0,1,by decide,by decide,by decide⟩
def last2 : Order3 := ⟨0,1,2,by decide,by decide,by decide⟩

variable (hg : Function.Bijective Γ)
  (hi : Function.Bijective (Γ - (LinearMap.id : End ℝ (Vec m))))
  {t : ℚ} (e : PairMesh.Space d l ≃ₗ[ℝ] Vec m) (he : ∀ x, Γ (e (x,0)) = (t : ℝ) • e (x,0))

include hg hi he

theorem chart2 : Nonempty ((N).RationalPair last2 t⁻¹ d l) := by
  let f := (sumReadings m).rangeRestrict
  let z := e.toLinearMap
  refine ⟨f.comp ((Γ.comp z).prod 0),f.comp ((0 : _ →ₗ[ℝ] Vec m).prod z),
    fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · intro x
    change Γ (e x) + Γ 0 = 0 + Γ (e x)
    simp
  · intro x y h
    change Γ (e x) + Γ 0 = Γ (e y) + Γ 0 at h
    exact e.injective (hg.1 (add_right_cancel h))
  · intro x y h
    change Γ (e x) + 0 - (0 + e x) = Γ (e y) + 0 - (0 + e y) at h
    simp only [add_zero,zero_add] at h
    exact e.injective (hi.1 h)
  · intro x
    change 0 + e (x,0) = ((t⁻¹ : ℚ) : ℝ) • (Γ (e (x,0)) + 0)
    rw [zero_add,add_zero,Rat.cast_inv,eigen_inverse hg.1 (he x)]

theorem chart0 : Nonempty ((N).RationalPair last0 (-(t-1)⁻¹) d l) := by
  let f := (sumReadings m).rangeRestrict
  let z := e.toLinearMap
  let A := Γ - LinearMap.id
  refine ⟨f.comp ((A.comp z).prod 0),f.comp ((-z).prod z),
    fun _ => rfl,fun _ => neg_add_cancel _,?_,?_,?_,?_⟩
  · intro x
    change (Γ (e x) - e x) + Γ 0 = -e x + Γ (e x)
    rw [map_zero,add_zero,sub_eq_add_neg,add_comm]
  · intro x y h
    change A (e x) + Γ 0 = A (e y) + Γ 0 at h
    exact e.injective (hi.1 (add_right_cancel h))
  · intro x y h
    change Γ (e x) - e x - -e x = Γ (e y) - e y - -e y at h
    simp only [sub_neg_eq_add,sub_add_cancel] at h
    exact e.injective (hg.1 h)
  · intro x
    have ha : A (e (x,0)) = ((t:ℝ)-1) • e (x,0) := by
      rw [sub_smul,one_smul,← he]
      rfl
    change -e (x,0) = ((-(t-1)⁻¹ : ℚ) : ℝ) • A (e (x,0))
    push_cast
    rw [neg_smul,eigen_inverse hi.1 ha]

theorem chart1 : Nonempty ((N).RationalPair last1 (t * (t-1)⁻¹) d l) := by
  let f := (sumReadings m).rangeRestrict
  let z := e.toLinearMap
  let A := Γ - LinearMap.id
  let g := Γ.comp z
  refine ⟨f.comp ((0 : _ →ₗ[ℝ] Vec m).prod (A.comp z)),f.comp ((-g).prod g),
    fun _ => rfl,fun _ => neg_add_cancel _,?_,?_,?_,?_⟩
  · intro x
    change 0 + Γ (Γ (e x) - e x) = -Γ (e x) + Γ (Γ (e x))
    rw [zero_add,map_sub,sub_eq_add_neg,add_comm]
  · intro x y h
    change 0 + Γ (A (e x)) = 0 + Γ (A (e y)) at h
    exact e.injective (hi.1 (hg.1 (add_left_cancel h)))
  · intro x y h
    change Γ (e x) - e x - Γ (e x) = Γ (e y) - e y - Γ (e y) at h
    rw [sub_right_comm,sub_self,zero_sub,sub_right_comm (Γ (e y)),sub_self,zero_sub,neg_inj] at h
    exact e.injective h
  · intro x
    have ha : A (e (x,0)) = ((t:ℝ)-1) • e (x,0) := by
      rw [sub_smul,one_smul,← he]
      rfl
    change Γ (e (x,0)) = ((t * (t-1)⁻¹ : ℚ) : ℝ) • A (e (x,0))
    push_cast
    rw [mul_smul,eigen_inverse hi.1 ha,he]

theorem charts (k : Sensor) : ∃ (o : Order3) (r : ℚ), o.k = k ∧
    Nonempty ((N).RationalPair o r d l) := by
  fin_cases k
  · exact ⟨last0,_,rfl,chart0 μ hg hi e he⟩
  · exact ⟨last1,_,rfl,chart1 μ hg hi e he⟩
  · exact ⟨last2,_,rfl,chart2 μ hg hi e he⟩

end ThreeSensors.Spectral
