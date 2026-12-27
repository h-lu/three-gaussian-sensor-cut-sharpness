module

public import Solution.Factor
public import Solution.Program
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Descending the given graph. Every linear functional on the reals over
the coefficient field, applied coordinatewise, preserves the equations. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
abbrev FieldOfData := IntermediateField ℚ ℝ

variable (K : FieldOfData) {m : ℕ} {M : Model}

def embed (m : ℕ) : (Fin m → K) →ₗ[K] Vec m where
  toFun x := WithLp.toLp 2 fun i => (x i : ℝ)
  map_add' x y := by ext i; exact K.coe_add _ _
  map_smul' c x := by ext i; exact K.coe_mul _ _

@[simp] theorem embed_apply (x : Fin m → K) (i : Fin m) :
    embed K m x i = (x i : ℝ) := rfl

theorem embed_injective (m : ℕ) : Function.Injective (embed K m) :=
  fun _ _ he => funext fun i => Subtype.ext (congrArg (fun x : Vec m => x i) he)

variable {K}

def extract (p : ℝ →ₗ[K] K) (m : ℕ) : Vec m →ₗ[K] (Fin m → K) where
  toFun x i := p (x i)
  map_add' _ _ := funext fun _ => map_add p _ _
  map_smul' c _ := funext fun _ => map_smul p c _

def part (p : ℝ →ₗ[K] K) (m : ℕ) : Vec m →ₗ[K] Vec m := (embed K m).comp (extract p m)

@[simp] theorem part_apply (p : ℝ →ₗ[K] K) (x : Vec m) (i : Fin m) :
    part p m x i = (p (x i) : ℝ) := rfl

def transform (M : Model) (p : ℝ →ₗ[K] K) :
    Readings M.m × Vec M.s →ₗ[K] Readings M.m × Vec M.s :=
  (LinearMap.piMap fun i => part p (M.m i)).prodMap (part p M.s)

def Defined (M : Model) (K : FieldOfData) : Prop :=
  ∀ p : ℝ →ₗ[K] K, ∀ z ∈ M.graph, transform M p z ∈ M.graph

theorem part_mul (p : ℝ →ₗ[K] K) {c : ℝ} (hc : c ∈ K) (x : ℝ) :
    c * (p x : ℝ) = (p (c*x) : ℝ) := by
  let t : K := ⟨c,hc⟩
  exact congrArg Subtype.val (map_smul p t x).symm

theorem exists_field (h : M.AlgebraicGraph) :
    ∃ K : FieldOfData, FiniteDimensional ℚ K ∧ Defined M K := by
  obtain ⟨r,a,b,ha,hb,_,he⟩ := h
  let A := Set.range (fun t : Fin r × (Σ i, Fin (M.m i)) => a t.1 t.2.1 t.2.2)
  let B := Set.range (fun t : Fin r × Fin M.s => b t.1 t.2)
  let S := A ∪ B
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  let K := IntermediateField.adjoin ℚ S
  have hA (j i k) : a j i k ∈ K :=
    IntermediateField.subset_adjoin ℚ S (.inl ⟨(j,⟨i,k⟩),rfl⟩)
  have hB (j k) : b j k ∈ K :=
    IntermediateField.subset_adjoin ℚ S (.inr ⟨(j,k),rfl⟩)
  refine ⟨K,IntermediateField.finiteDimensional_adjoin ?_,?_⟩
  · rintro _ (⟨⟨j,i,k⟩,rfl⟩ | ⟨⟨j,k⟩,rfl⟩)
    · exact (ha j i k).isIntegral
    · exact (hb j k).isIntegral
  · rintro p ⟨x,v⟩ hv
    apply (he _ _).mpr
    intro j
    change (∑ i, ∑ k, a j i k * (p (x i k) : ℝ)) = ∑ k, b j k * (p (v k) : ℝ)
    have hh := congrArg (fun z => (p z : ℝ)) ((he x v).mp hv j)
    simp only [map_sum,IntermediateField.coe_sum] at hh
    simpa only [part_mul p (hA j _ _),part_mul p (hB j _)] using hh

end ThreeSensors.FieldCode
