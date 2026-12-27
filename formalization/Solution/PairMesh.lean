module

public import Solution.PairTest
public import Solution.TwoSamples

/-! A product mesh whose first factor lies in the selected eigenspace.
Both single points and distinct sums have the stated spacing. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors

namespace Mesh
variable {d n : ℕ} {h : ℝ}

def sumIndex (x y : Mesh d n) : Mesh d (2*n) :=
  fun i => ⟨(x i).val + (y i).val,by have := (x i).isLt; have := (y i).isLt; omega⟩

theorem point_sum (x y : Mesh d n) :
    point h (sumIndex x y) = point h x + point h y := by
  ext i
  simp [point,sumIndex,mul_add]

end Mesh
namespace PairMesh

abbrev Index (d l n : ℕ) := Mesh d n × Mesh l n
abbrev Space (d l : ℕ) := Coords d × Coords l
variable {d l n : ℕ} {h : ℝ}

def point (h : ℝ) (x : Index d l n) : Space d l :=
  (Mesh.point h x.1,Mesh.point h x.2)

theorem norm_point (hh : 0 < h) (x : Index d l n) : ‖point h x‖ ≤ h*n := by
  rw [Prod.norm_def]
  exact max_le (Mesh.norm_point hh.le x.1) (Mesh.norm_point hh.le x.2)

theorem spacing (hh : 0 < h) {x y : Index d l n} (hne : x ≠ y) :
    h ≤ ‖point h x - point h y‖ := by
  rw [Prod.norm_def]
  by_cases e : x.1 = y.1
  · exact le_max_of_le_right (Mesh.spacing hh (show x.2 ≠ y.2 from fun f => hne (Prod.ext e f)))
  · exact le_max_of_le_left (Mesh.spacing hh e)

theorem injective (hh : 0 < h) : Function.Injective (point (d := d) (l := l) (n := n) h) := by
  intro x y e
  by_contra hne
  have hh' := spacing hh hne
  rw [e,sub_self,norm_zero] at hh'
  exact hh.not_ge hh'

theorem sum_point (x y : Index d l n) :
    point h (Mesh.sumIndex x.1 y.1,Mesh.sumIndex x.2 y.2) = point h x + point h y :=
  Prod.ext (Mesh.point_sum _ _) (Mesh.point_sum _ _)

theorem sum_spacing (hh : 0 < h) {x y u v : Index d l n}
    (hne : point h x + point h y ≠ point h u + point h v) :
    h ≤ ‖(point h x + point h y) - (point h u + point h v)‖ := by
  rw [← sum_point,← sum_point] at hne ⊢
  exact spacing hh (fun e => hne (congrArg (point h) e))

theorem residual {E : Type} [AddCommGroup E] [Module ℝ E] (A : Space d l →ₗ[ℝ] E)
    (ha : ∀ x, A (x,0) = 0) (h : ℝ) (hn : 0 < n) :
    FD.H (Setoid.ker (fun i : Index d l n => A (point h i))) ≤ l * log n := by
  let : NeZero n := ⟨hn.ne'⟩
  have he : Setoid.ker (Prod.snd : Index d l n → Mesh l n) ≤
      Setoid.ker (fun i : Index d l n => A (point h i)) := by
    intro i j e
    change i.2 = j.2 at e
    apply Setoid.ker_def.mpr
    apply sub_eq_zero.mp
    rw [← map_sub,show point h i - point h j =
      (Mesh.point h i.1 - Mesh.point h j.1,0) by simp [point,e],ha]
  apply (FD.H_anti he).trans
  have : Setoid.ker (Prod.snd : Index d l n → Mesh l n) = (⊤ : Setoid (Mesh d n)).prod ⊥ :=
    Setoid.ext fun _ _ => ⟨fun e => ⟨trivial,e⟩,And.right⟩
  rw [this,FD.H_prod,FD.H_top,FD.H_bot,zero_add,card_mesh,Nat.cast_pow,log_pow]

end PairMesh
end ThreeSensors
