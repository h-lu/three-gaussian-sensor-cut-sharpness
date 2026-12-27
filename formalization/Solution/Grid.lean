module

public import Solution.DegreeBasis

/-! A fixed denominator for a rational linear map on a coordinate lattice.
The bound is uniform even for unbounded inputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

def Whole (x : ℚ) : Prop := ∃ z : ℤ, (z : ℚ) = x

theorem Whole.zero : Whole 0 := ⟨0,by simp⟩

theorem Whole.mul {x y : ℚ} (hx : Whole x) (hy : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a*b,by simp⟩

theorem Whole.sum {I : Type} [Fintype I] {x : I → ℚ}
    (h : ∀ i, Whole (x i)) : Whole (∑ i, x i) := by
  choose z hz using h
  exact ⟨∑ i, z i,by simp [hz]⟩

theorem Whole.enlarge {x : ℚ} {d D : ℕ} (h : Whole (d*x)) (hd : d ∣ D) : Whole (D*x) := by
  obtain ⟨a,rfl⟩ := hd
  rw [Nat.cast_mul,mul_comm (d : ℚ),mul_assoc]
  exact Whole.mul ⟨a,by simp⟩ h

theorem whole_uniform {I : Type} [Fintype I] {E : I → Type} (P : ∀ i, E i → Prop)
    (f : ∀ i, E i → ℚ) (h : ∀ i, ∃ d : ℕ, 0 < d ∧ ∀ x, P i x → Whole (d * f i x)) :
    ∃ d : ℕ, 0 < d ∧ ∀ i x, P i x → Whole (d * f i x) := by
  choose d hd he using h
  exact ⟨∏ i, d i,Finset.prod_pos fun i _ => hd i,fun i x hx =>
    (he i x hx).enlarge (Finset.dvd_prod_of_mem d (Finset.mem_univ i))⟩

variable {E F : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]

def Grid (P : E → Prop) : Prop :=
  ∀ f : E →ₗ[ℚ] ℚ, ∃ d : ℕ, 0 < d ∧ ∀ x, P x → Whole (d * f x)

theorem whole_grid : Grid Whole := by
  intro f
  obtain ⟨d,hd,z,hz⟩ := common_denominator (fun _ : Unit => f 1)
  refine ⟨d,hd,fun x hx => ?_⟩
  have he : f x = x * f 1 := by simpa using map_smul f x (1 : ℚ)
  rw [he,mul_left_comm]
  exact hx.mul ⟨z (),hz ()⟩

theorem Grid.pi {I : Type} [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℚ (V i)] {P : ∀ i, V i → Prop} (h : ∀ i, Grid (P i)) :
    Grid (fun x : (i : I) → V i => ∀ i, P i (x i)) := by
  classical
  intro f
  let g (i : I) := f.comp (LinearMap.single ℚ V i)
  obtain ⟨d,hd,he⟩ := whole_uniform P (fun i => g i) (fun i => h i (g i))
  refine ⟨d,hd,fun x hx => ?_⟩
  have hs : f x = ∑ i, g i (x i) := by
    conv_lhs => rw [← Finset.univ_sum_single x,map_sum]
    rfl
  rw [hs,Finset.mul_sum]
  exact Whole.sum fun i => he i _ (hx i)

theorem Grid.via {P : E → Prop} {Q : F → Prop} (h : Grid P) (e : E →ₗ[ℚ] F)
    (he : ∀ y, Q y → ∃ x, P x ∧ e x = y) : Grid Q := by
  intro f
  obtain ⟨d,hd,hh⟩ := h (f.comp e)
  refine ⟨d,hd,fun y hy => ?_⟩
  obtain ⟨x,hx,rfl⟩ := he y hy
  exact hh _ hx

theorem Grid.rows {P : E → Prop} (h : Grid P) {I : Type} [Fintype I]
    (f : I → E →ₗ[ℚ] ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∀ i x, P x → Whole (d * f i x) :=
  whole_uniform (E := fun _ => E) (fun _ => P) (fun i => f i) fun i => h (f i)

end ThreeSensors.FieldCode
