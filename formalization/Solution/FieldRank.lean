module

public import Solution.Descent

/-! The quotient rank can be bounded using field-valued generators.
A finite-dimensional range suffices for all projected outputs. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode
variable {K : FieldOfData} {M : Model}

abbrev Ambient (M : Model) := M.EquationSpace ⧸ M.B.range

def projected (M : Model) (K : FieldOfData) : Submodule K (Ambient M) :=
  (⨆ i, space M K i).map (M.D.restrictScalars K)

instance finite_proj : FiniteDimensional K (projected M K) := by
  have hf : Module.Finite K ↥(⨆ i, space M K i) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_iSup _ (fun i => Module.Finite.iff_fg.mp inferInstance))
  unfold projected
  infer_instance

instance finite_proj_rat [FiniteDimensional ℚ K] : FiniteDimensional ℚ (projected M K) :=
  Module.Finite.trans K _

def retract (M : Model) (K : FieldOfData) : Ambient M →ₗ[K] projected M K :=
  (LinearMap.id (M := ↥(projected M K)) (R := K)).exists_extend.choose

def q (M : Model) (K : FieldOfData) : M.EquationSpace →ₗ[K] projected M K :=
  (retract M K).comp (M.D.restrictScalars K)

theorem q_zero {x : M.EquationSpace} (hx : M.D x = 0) : q M K x = 0 :=
  show retract M K (M.D x) = 0 by rw [hx,map_zero]

theorem q_spec {i : Sensor} {x : M.EquationSpace} (hx : x ∈ space M K i) :
    (q M K x).val = M.D x := by
  let y : projected M K := ⟨M.D x,x,Submodule.mem_iSup_of_mem i hx,rfl⟩
  have he : retract M K (M.D x) = y := DFunLike.congr_fun
    (LinearMap.id (M := ↥(projected M K)) (R := K)).exists_extend.choose_spec y
  exact congrArg Subtype.val he

def ordinary (M : Model) (K : FieldOfData) (S : Block) (x : M.EquationSpace) : Prop :=
  ∀ i ∈ S.val, x ∈ space M K i

def mixed (M : Model) (K : FieldOfData) (x y : M.EquationSpace) : Prop :=
  x ∈ space M K 0 ∧ y ∈ space M K 1 ∧ x + y ∈ space M K 2

theorem Defined.rank (h : Defined M K) (J : Finset Block) (E : Plane)
    {Y : Type} [AddCommGroup Y] [Module K Y] [Module ℚ Y] [IsScalarTower ℚ K Y]
    [FiniteDimensional K Y] (g : Y →ₗ[K] Ambient M) (b : M.EquationSpace →ₗ[K] Y)
    (hb : ∀ {i : Sensor} {x : M.EquationSpace}, x ∈ space M K i → g (b x) = M.D x)
    (V : Submodule K Y)
    (ho : ∀ S ∈ J, ∀ x, ordinary M K S x → b x ∈ V)
    (hm : ∀ c ∈ E, ∀ x y, mixed M K x y → c.1 • b x + c.2 • b y ∈ V) :
    M.quotientRank J E ≤ finrank K V := by
  let W := V.map g
  let Z := Submodule.span ℝ (W : Set (Ambient M))
  have hd : finrank ℝ Z ≤ finrank K V := (span_dim K W).trans (Submodule.finrank_map_le _ _)
  suffices (M.mixed E ⊔ ⨆ S ∈ J, M.common S).map M.D ≤ Z from
    (Submodule.finrank_mono this).trans hd
  apply Submodule.map_le_iff_le_comap.mpr
  refine sup_le ((M.mixed_le_iff _ _).mpr ?_) (iSup₂_le fun S hs x hx => ?_)
  · rintro c hc _ ⟨w,rfl⟩
    apply h.span_proj
    intro p
    let u := h.proj p w.val.1
    let v := h.proj p w.val.2
    have huv : mixed M K u v :=
      ⟨h.proj_mem p w.property.1,h.proj_mem p w.property.2.1,
        by unfold u v; rw [← map_add]; exact h.proj_mem p w.property.2.2⟩
    apply Submodule.subset_span
    refine ⟨_,hm c hc u v huv,?_⟩
    rw [map_add,g.map_smul_of_tower,g.map_smul_of_tower,hb huv.1,hb huv.2.1,Model.pencil_apply,Rat.cast_smul_eq_qsmul,
      Rat.cast_smul_eq_qsmul,map_add,map_add]
    simp only [LinearMap.map_smul_of_tower,u,v]
  · apply h.span_proj x
    intro p
    have hu : ordinary M K S (h.proj p x) := fun i hi =>
      h.proj_mem p (M.common_le S hi hx)
    obtain ⟨i,hi⟩ := S.property
    exact Submodule.subset_span (show M.D (h.proj p x) ∈ W from
      ⟨_,ho S hs _ hu,hb (hu i hi)⟩)

end ThreeSensors.FieldCode
