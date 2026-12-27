module

public import Solution.FieldCore
public import Solution.Blowup

/-! From integer multiplicities to simultaneous independent projected
generators on a finite number of copies. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable {K : FieldOfData} {M : Model} {N : Counts} {l k : ℕ}

def Capacity (M : Model) (K : FieldOfData) (l : ℕ) (N : Counts) : Prop :=
  ∀ (J : Finset Block) (E : Plane), (∑ S ∈ J, N.n S) + N.t * finrank ℚ E ≤
    l * finrank ℚ K * M.quotientRank J E

def Allocation (M : Model) (K : FieldOfData) (l : ℕ) (N : Counts) (a : Triple) : Prop :=
  ∀ i, (l : ℝ) * finrank ℚ K * finrank ℝ (M.U i) ≤
    finrank ℚ (N.localPart i) + (l : ℝ) * finrank ℚ K * a i

abbrev Params (M : Model) (K : FieldOfData) (N : Counts) (l : ℕ) :=
  Fin l → ↥(allowed M K N)

variable {Y : Type} [AddCommGroup Y] [Module K Y] [Module ℚ Y] [IsScalarTower ℚ K Y]
  (b : M.EquationSpace →ₗ[K] Y)

theorem Defined.hall [FiniteDimensional ℚ K] [FiniteDimensional K Y] (h : Defined M K)
    (g : Y →ₗ[K] Ambient M)
    (hb : ∀ {i : Sensor} {x : M.EquationSpace}, x ∈ space M K i → g (b x) = M.D x)
    (hc : Capacity M K l N) :
    Blowup.Hall (G := Params M K N l) (E := N.Dom) (F := Fin l → Y) (family N b l) := by
  intro V
  have hd := h.rank (N.active V) (N.dirs V) g b hb (core K (output b V l)) (ordinary_core b V l) (mixed_core b V l)
  exact (N.dim_le V).trans ((hc (N.active V) (N.dirs V)).trans
    ((Nat.mul_le_mul_left (l * finrank ℚ K) hd).trans (core_dim K (output b V l))))

def assembled (a : Fin k → Fin k → Params M K N l) :
    (Fin k → N.Dom) →ₗ[ℚ] (Fin (k*l) → M.EquationSpace) :=
  LinearMap.pi fun m => ∑ j,
    (a (finProdFinEquiv.symm m).1 j (finProdFinEquiv.symm m).2).val.comp (LinearMap.proj j)

theorem assembled_mem (a : Fin k → Fin k → Params M K N l) {i : Sensor}
    {x : Fin k → N.Dom} (hx : x ∈ Blowup.power (N.localPart i) k) (m : Fin (k*l)) :
    assembled a x m ∈ space M K i := by
  simp only [assembled,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply]
  exact Submodule.sum_mem _ fun j _ =>
    (a _ j _).property i _ (Blowup.mem_power.mp hx j)

theorem assembled_zero (a : Fin k → Fin k → Params M K N l)
    (ha : Function.Injective (Blowup.array (G := Params M K N l) (E := N.Dom)
      (F := Fin l → Y) (family N b l) a))
    (hb : ∀ x, M.D x = 0 → b x = 0) (x : Fin k → N.Dom)
    (hx : ∀ m, M.D (assembled a x m) = 0) : x = 0 := by
  apply ha
  rw [map_zero]
  funext i j
  rw [Blowup.array_apply,Finset.sum_apply]
  have he := hb _ (hx (finProdFinEquiv (i,j)))
  simpa only [family_apply,Pi.zero_apply,assembled,LinearMap.pi_apply,LinearMap.sum_apply,LinearMap.comp_apply,
    LinearMap.proj_apply,Equiv.symm_apply_apply,map_sum] using he

theorem Defined.matrix [FiniteDimensional ℚ K] (h : Defined M K) (hc : Capacity M K l N) :
    ∃ k : ℕ, 0 < k ∧ ∃ T : (Fin k → N.Dom) →ₗ[ℚ] (Fin (k*l) → M.EquationSpace),
      (∀ i, ∀ x ∈ Blowup.power (N.localPart i) k, ∀ m, T x m ∈ space M K i) ∧
      ∀ x, (∀ m, M.D (T x m) = 0) → x = 0 := by
  let n := finrank ℚ N.Dom
  let k := n*n+1
  have hall := h.hall (q M K) (projected M K).subtype (fun hx => q_spec hx) hc
  obtain ⟨a,ha⟩ := Blowup.exists_injective _ hall (show n*n < k from Nat.lt_succ_self _)
  exact ⟨k,Nat.succ_pos _,assembled a,fun _ _ hx => assembled_mem a hx,
    assembled_zero (q M K) a ha (fun _ hz => q_zero hz)⟩

end ThreeSensors.FieldCode
