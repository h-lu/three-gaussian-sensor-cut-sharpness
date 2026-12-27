module

public import Solution.PrivateProgram

/-! A separate perturbation on each supported singleton. The additional
input need not be a complementary subspace of the private readings. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Model
variable (M : Model)

abbrev Pads := (j : Sensor) → M.privateImage j

variable {E : Type} [AddCommGroup E] [Module ℝ E]

abbrev Test (M : Model) (E : Type) := M.Pads × E

abbrev testPoint := LinearMap.snd ℝ M.Pads E

def pad (j : Sensor) : M.Test E →ₗ[ℝ] M.privateImage j :=
  (LinearMap.proj j).comp (LinearMap.fst ℝ M.Pads E)

def padVal (j : Sensor) : M.Test E →ₗ[ℝ] Vec M.s :=
  (M.privateImage j).subtype.comp (M.pad j)

structure PrivateTest (J : E →ₗ[ℝ] M.X) where
  L : M.Test E →ₗ[ℝ] M.X
  target : ∀ x, M.F (L x) = M.F (J x.2) - ∑ j, M.padVal j x
  local_eq : ∀ j x y, M.reading j (J x.2) = M.reading j (J y.2) →
    M.padVal j x = M.padVal j y → M.reading j (L x) = M.reading j (L y)
  vary : ∀ j v, v ∈ M.privateImage j →
    ∃ x, x.2 = (0:E) ∧ L x ∈ M.variations {j} ∧ M.F (L x) = v

theorem privateTest (J : E →ₗ[ℝ] M.X) : Nonempty (M.PrivateTest J) := by
  choose g hg he using fun j => lift_on M.F (M.variations {j})
  let P (j : Sensor) := (g j).comp (M.padVal (E := E) j)
  let L := J.comp (M.testPoint (E := E)) - ∑ j, P j
  have eq (x : M.Test E) : L x = J x.2 - ∑ j, g j (M.padVal j x) := by
    simp only [L,P,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.comp_apply,
      testPoint,LinearMap.snd_apply]
  have he' (x : M.Test E) (j : Sensor) : M.F (g j (M.padVal j x)) = M.padVal j x :=
    he j _ (x.1 j).property
  have hl (x : M.Test E) (j : Sensor) :
      M.reading j (L x) = M.reading j (J x.2) - M.reading j (g j (M.padVal j x)) := by
    rw [eq,map_sub,map_sum,Finset.sum_eq_single j]
    · intro i _ hij
      exact (M.mem_variations_iff _ _).mp (hg i (M.padVal i x)) j (by simpa using hij.symm)
    · simp
  refine ⟨L,?_,?_,?_⟩
  · intro x
    simp only [eq,map_sub,map_sum,he']
  · intro j x y h h'
    rw [hl,hl,h,h']
  · intro j v hv
    let x : M.Test E := (Pi.single j (-⟨v,hv⟩),0)
    have hx : L x = g j v := by
      have hd (i : Sensor) (hi : i ≠ j) : M.padVal i x = 0 := by
        change ((Pi.single j (-⟨v,hv⟩) : M.Pads) i).val = 0
        rw [Pi.single_eq_of_ne hi]
        rfl
      have hd' : M.padVal j x = -v := by
        change ((Pi.single j (-⟨v,hv⟩) : M.Pads) j).val = -v
        rw [Pi.single_eq_same]
        rfl
      rw [eq,Finset.sum_eq_single j]
      · rw [hd',map_neg,show x.2 = 0 from rfl,map_zero,zero_sub,neg_neg]
      · intro i _ hi
        rw [hd i hi,map_zero]
      · simp
    exact ⟨x,rfl,hx.symm ▸ hg j v,by rw [hx]; exact he j v hv⟩

end ThreeSensors.Model
