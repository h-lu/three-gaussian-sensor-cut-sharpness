module

public import Solution.Grid
public import Solution.FieldData

/-! Two dual systems of rational coordinates. A functional taking 1 to
1 makes multiplication a nondegenerate pairing on the number field. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

variable (K : FieldOfData) [FiniteDimensional ℚ K]

abbrev Deg (K : FieldOfData) := Fin (finrank ℚ K)
abbrev basis := finBasis ℚ K

omit [FiniteDimensional ℚ K] in
theorem functional : ∃ f : K →ₗ[ℚ] ℚ, f 1 = 1 := by
  obtain ⟨f,hf⟩ := (LinearMap.toSpanSingleton ℚ K 1).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton ℚ one_ne_zero)
  exact ⟨f,by simpa using DFunLike.congr_fun hf (1 : ℚ)⟩

def τ := (functional K).choose

omit [FiniteDimensional ℚ K] in
@[simp] theorem tau_one : τ K 1 = 1 := (functional K).choose_spec

def pair (c : K) : K →ₗ[ℚ] ℚ := (τ K).comp (LinearMap.mul ℚ K c)

omit [FiniteDimensional ℚ K] in
theorem pair_apply (c x : K) : pair K c x = τ K (c*x) := rfl

def dual : K ≃ₗ[ℚ] (Deg K → ℚ) := by
  let f := LinearMap.pi fun i => pair K (basis K i)
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro x hx
    change x = 0
    by_contra hn
    have ha (c : K) : τ K (c*x) = 0 := by
      have he (i) : τ K (basis K i * x) = 0 := congrFun (LinearMap.mem_ker.mp hx) i
      rw [← (basis K).sum_repr c,Finset.sum_mul,map_sum]
      simp only [smul_mul_assoc,map_smul,he,smul_zero,Finset.sum_const_zero]
    simpa [hn] using ha x⁻¹
  exact LinearEquiv.ofBijective f ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [finrank_pi,Fintype.card_fin])).mp hi⟩

@[simp] theorem dual_apply (x : K) (i : Deg K) : dual K x i = τ K (basis K i * x) := rfl

def Integral (x : K) : Prop := ∀ i, Whole (dual K x i)

def Small (x : K) : Prop := ∀ i, Whole ((basis K).repr x i)

def ProductGrid (z : K) : Prop := ∃ c x : K, Small K c ∧ Integral K x ∧ c*x = z

theorem integral_grid : Grid (Integral K) := by
  apply Grid.via (Grid.pi (I := Deg K) (V := fun _ => ℚ) (P := fun _ => Whole)
    (fun _ => whole_grid)) (dual K).symm.toLinearMap
  exact fun x hx => ⟨dual K x,hx,(dual K).symm_apply_apply x⟩

theorem product_grid : Grid (ProductGrid K) := by
  intro f
  let g (i : Deg K) := f.comp (LinearMap.mul ℚ K (basis K i))
  obtain ⟨d,hd,he⟩ := (integral_grid K).rows g
  refine ⟨d,hd,?_⟩
  rintro _ ⟨c,x,hc,hx,rfl⟩
  rw [← (basis K).sum_repr c,Finset.sum_mul,map_sum,Finset.mul_sum]
  apply Whole.sum
  intro i
  rw [smul_mul_assoc,map_smul,smul_eq_mul,mul_left_comm]
  exact (hc i).mul (he i x hx)

end ThreeSensors.FieldCode
