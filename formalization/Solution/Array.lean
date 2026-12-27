module

public import Solution.RankPerturbation

/-! The linear family acts independently in each entry of a square block matrix. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Blowup
variable {E F G : Type} [AddCommGroup E] [Module ℚ E]
  [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]
  (L : G →ₗ[ℚ] E →ₗ[ℚ] F) {k : ℕ}

def images (V : Submodule ℚ E) : Submodule ℚ F := ⨆ g, V.map (L g)

theorem image_mem {V : Submodule ℚ E} (g : G) {v : E} (hv : v ∈ V) :
    L g v ∈ images L V :=
  (le_iSup (fun g => V.map (L g)) g) (Submodule.mem_map_of_mem hv)

def Hall : Prop := ∀ V : Submodule ℚ E, finrank ℚ V ≤ finrank ℚ (images L V)

def array : (Fin k → Fin k → G) →ₗ[ℚ] (Fin k → E) →ₗ[ℚ] (Fin k → F) where
  toFun a := LinearMap.pi fun i => ∑ j, (L (a i j)).comp (LinearMap.proj j)
  map_add' a b := by ext; simp [LinearMap.sum_apply, Finset.sum_add_distrib]
  map_smul' c a := by ext; simp [LinearMap.sum_apply, Finset.smul_sum]

theorem array_apply (a : Fin k → Fin k → G) (x : Fin k → E) (i : Fin k) :
    array L a x i = ∑ j, L (a i j) (x j) := by
  simp [array,LinearMap.sum_apply]

def power (V : Submodule ℚ E) (k : ℕ) : Submodule ℚ (Fin k → E) :=
  (LinearMap.piMap fun _ => V.subtype).range

theorem mem_power {V : Submodule ℚ E} {x : Fin k → E} :
    x ∈ power V k ↔ ∀ j, x j ∈ V :=
  ⟨by rintro ⟨z,rfl⟩ j; exact (z j).property, fun h => ⟨fun j => ⟨x j,h j⟩,rfl⟩⟩


theorem dim_power [FiniteDimensional ℚ E] (V : Submodule ℚ E) (k : ℕ) :
    finrank ℚ (power V k) = k * finrank ℚ V := by
  have hi : Function.Injective (LinearMap.piMap fun _ : Fin k => V.subtype) :=
    fun _ _ h => funext fun i => Subtype.ext (congrFun h i)
  rw [power,LinearMap.finrank_range_of_inj hi,finrank_pi_fintype]
  simp

def cols (x : Fin k → E) := Submodule.span ℚ (Set.range x)

theorem mem_cols (x : Fin k → E) (j : Fin k) : x j ∈ cols x :=
  Submodule.subset_span (Set.mem_range_self _)

def select {ι : Type} (j : ι → Fin k) : (Fin k → E) →ₗ[ℚ] (ι → E) :=
  LinearMap.pi fun i => LinearMap.proj (j i)

def evalRow (x : Fin k → E) : (Fin k → G) →ₗ[ℚ] F where
  toFun b := ∑ j, L (b j) (x j)
  map_add' a b := by simp [Finset.sum_add_distrib]
  map_smul' c b := by simp [Finset.smul_sum]

theorem evalRow_single (x : Fin k → E) (j : Fin k) (g : G) :
    evalRow L x (Pi.single j g) = L g (x j) := by
  change (∑ i, L ((Pi.single j g : Fin k → G) i) (x i)) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

/-- Every desired output on x can be achieved while killing y, if y vanishes
on a spanning set of column indices for x. -/
theorem interpolate {ι : Type} {j : ι → Fin k} {x y : Fin k → E}
    (hs : Submodule.span ℚ (Set.range (x ∘ j)) = cols x)
    (hy : select j y = 0) {z : Fin k → F} (hz : z ∈ power (images L (cols x)) k) :
    ∃ b, array L b x = z ∧ array L b y = 0 := by
  let R := (evalRow L y).ker.map (evalRow L x)
  have hle : images L (cols x) ≤ R := by
    apply iSup_le
    intro g
    apply Submodule.map_le_iff_le_comap.mpr
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : y (j i) = 0 := congrFun hy i
    exact ⟨Pi.single (j i) g, LinearMap.mem_ker.mpr (by rw [evalRow_single,hi,map_zero]),
      evalRow_single L x _ _⟩
  have hrow (i : Fin k) : ∃ b, b ∈ (evalRow L y).ker ∧ evalRow L x b = z i :=
    hle (mem_power.mp hz i)
  choose b hb he using hrow
  refine ⟨b,funext fun i => ?_,funext fun i => ?_⟩
  · rw [array_apply]; exact he i
  · rw [array_apply]; exact LinearMap.mem_ker.mp (hb i)

end ThreeSensors.Blowup
