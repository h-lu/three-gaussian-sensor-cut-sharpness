module

public import Solution.GeneratorsK

/-! The largest field subspace whose entire power lies in a rational
subspace of the product. Field size and copy count enter separately. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode

variable (K : FieldOfData) {Y : Type} [AddCommGroup Y] [Module K Y] [Module ℚ Y]
  [IsScalarTower ℚ K Y] {l : ℕ}

def core (W : Submodule ℚ (Fin l → Y)) : Submodule K Y where
  carrier := {y | ∀ a : Fin l → K, (fun j => a j • y) ∈ W}
  zero_mem' := by simp; exact zero_mem _
  add_mem' := by
    intro x y hx hy a
    simp only [smul_add]
    exact add_mem (hx a) (hy a)
  smul_mem' := by
    intro c x hx a
    simp only [smul_smul]
    exact hx (fun j => a j * c)

theorem core_power (W : Submodule ℚ (Fin l → Y)) :
    Blowup.power ((core K W).restrictScalars ℚ) l ≤ W := by
  intro z hz
  have he : ∑ i : Fin l, (fun j => (Pi.single i (1 : K) : Fin l → K) j • z i) = z := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      simp [Pi.single_eq_of_ne hne.symm]
    · simp
  rw [← he]
  exact W.sum_mem fun i _ => (show z i ∈ core K W from Blowup.mem_power.mp hz i)
    (Pi.single i 1)

theorem core_dim [FiniteDimensional ℚ K] [FiniteDimensional K Y]
    (W : Submodule ℚ (Fin l → Y)) :
    l * finrank ℚ K * finrank K (core K W) ≤ finrank ℚ W := by
  have : FiniteDimensional ℚ Y := Module.Finite.trans K Y
  have hu := Submodule.finrank_mono (core_power K W)
  rw [Blowup.dim_power] at hu
  rw [mul_assoc,finrank_mul_finrank]
  exact hu

variable {K} {M : Model} {N : Counts} (b : M.EquationSpace →ₗ[K] Y)
  (V : Submodule ℚ N.Dom) (l : ℕ)

abbrev output := Blowup.images (E:=N.Dom) (G:=Fin l → ↥(allowed M K N)) (F:=Fin l → Y)
  (family N b l) V

theorem eval_mem (f : allowed M K N) {v : N.Dom} (hv : v ∈ V) :
    b (f.val v) ∈ core K (output b V l) := by
  intro a
  have ht := Blowup.image_mem (E:=N.Dom) (G:=Fin l → ↥(allowed M K N)) (F:=Fin l → Y) (family N b l) (fun j => scale (a j) f) hv
  have he : (fun j => a j • b (f.val v)) =
      family N b l (fun j => scale (a j) f) v :=
    funext fun j => (map_smul b (a j) (f.val v)).symm
  rw [he]
  exact ht

theorem ordinary_core (S : Block) (hs : S ∈ N.active V) (x : M.EquationSpace)
    (hx : ordinary M K S x) : b x ∈ core K (output b V l) := by
  obtain ⟨v,hv,j,hj⟩ := N.mem_active.mp hs
  have hh := eval_mem b V l (ordinaryMap j hx) hv
  change b (v.1 S j • x) ∈ _ at hh
  rw [b.map_smul_of_tower] at hh
  simpa only [inv_smul_smul₀ hj] using
    (core K (output b V l)).smul_of_tower_mem (v.1 S j)⁻¹ hh

theorem mixed_core (c : ℚ × ℚ) (hc : c ∈ N.dirs V) (x y : M.EquationSpace)
    (h : mixed M K x y) :
    c.1 • b x + c.2 • b y ∈ core K (output b V l) := by
  let T := core K (output b V l)
  induction hc using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨v,hv,j,rfl⟩ := ha
    have ht := eval_mem b V l (mixedMap j h) hv
    change b ((v.2 j).1 • x + (v.2 j).2 • y) ∈ _ at ht
    rwa [map_add,b.map_smul_of_tower,b.map_smul_of_tower] at ht
  | zero => simp
  | add u v _ _ hu hv => simpa [add_smul,add_add_add_comm] using add_mem hu hv
  | smul r u _ hu => simpa [smul_add,mul_smul] using T.smul_of_tower_mem r hu

end ThreeSensors.FieldCode
