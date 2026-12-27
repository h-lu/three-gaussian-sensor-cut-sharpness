module

public import Solution.WideProgram
public import Solution.TwoKernels

/-! Kernels of the local quotient readings and their rank increments
when a shared subspace is added. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model
variable (M : Model) (a : Triple)

def exterior (j : Sensor) := (M.outsideLocal a j).comp (M.reading j)

def hidden (j : Sensor) := M.F.ker ⊓ (M.exterior a j).ker

def extDim (U : Submodule ℝ M.X) (j : Sensor) : ℝ :=
  finrank ℝ (U.map (M.exterior a j))

theorem exterior_zero (j : Sensor) {x : M.X} :
    M.exterior a j x = 0 ↔ M.reading j x ∈ M.visible a j :=
  Submodule.Quotient.mk_eq_zero _

theorem core_le_hidden (j : Sensor) : M.core a ≤ M.hidden a j :=
  fun x hx => ⟨hx.1,(M.exterior_zero a j).mpr ⟨x,hx.2,rfl⟩⟩

theorem hidden_le (j : Sensor) : M.hidden a j ≤ M.F.ker := inf_le_left

theorem hidden_visible {U : Submodule ℝ M.X} {j : Sensor} (h : U ≤ M.hidden a j) :
    U.map (M.reading j) ≤ M.visible a j := by
  rintro _ ⟨x,hx,rfl⟩
  exact (M.exterior_zero a j).mp (h hx).2

theorem hidden_of_tight {j : Sensor} {S : Finset Sensor} (hs : M.tight a S)
    (hc : {j}ᶜ ⊆ S) : M.hidden a j = M.core a := by
  refine le_antisymm ?_ (M.core_le_hidden a j)
  intro x hx
  obtain ⟨u,hu,he⟩ := (M.exterior_zero a j).mp hx.2
  have hz : x - u ∈ M.variations S := by
    apply (M.mem_variations_iff _ _).mpr
    intro i hi
    have e : i = j := by
      by_contra hn
      exact hi (hc (by simp [hn]))
    subst i
    change M.reading j (x - u) = 0
    rw [map_sub,he,sub_self]
  exact ⟨hx.1,(sub_add_cancel x u) ▸
    (M.active a).add_mem (M.le_active a hs hz) hu⟩

theorem dim_hidden {R : Submodule ℝ M.X} {j : Sensor} (h : R ≤ M.hidden a j)
    (U : Submodule ℝ M.X) : M.extDim a (U ⊔ R) j = M.extDim a U j := by
  have hz : R.map (M.exterior a j) = ⊥ :=
    bot_unique (by rintro _ ⟨x,hx,rfl⟩; exact (h hx).2)
  rw [extDim,extDim,Submodule.map_sup,hz,sup_bot_eq]

theorem dim_core (j : Sensor) : M.extDim a (M.core a) j = 0 := by
  have h := M.dim_hidden a (M.core_le_hidden a j) ⊥
  rw [bot_sup_eq] at h
  rw [h,extDim,Submodule.map_bot,finrank_bot,Nat.cast_zero]

theorem full_exterior (h : M.Valid) (ha : (M.active a).map M.F = ⊤) (j : Sensor) :
    M.extDim a M.F.ker j + finrank ℝ (M.visible a j) = M.m j := by
  have he : M.F.ker.map (M.exterior a j) = ⊤ := by
    apply top_unique
    intro v _
    obtain ⟨z,rfl⟩ := (M.visible a j).mkQ_surjective v
    obtain ⟨x,rfl⟩ := h.2.2.2.2.1 j z
    have hx : M.F x ∈ (M.active a).map M.F := by rw [ha]; trivial
    obtain ⟨u,hu,hf⟩ := hx
    refine ⟨x-u,LinearMap.mem_ker.mpr (by rw [map_sub,hf,sub_self]),?_⟩
    rw [map_sub,(M.exterior_zero _ _).mpr ⟨_,hu,rfl⟩,sub_zero]
    rfl
  rw [extDim,he,finrank_top]
  have hd := (M.visible a j).finrank_quotient_add_finrank
  rw [finrank_vec] at hd
  exact_mod_cast hd

end ThreeSensors.Model
