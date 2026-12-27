module

public import Solution.Graph

/-! Projection ranks and the rational coefficient plane of Definition 2.3. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors

section Rank
variable {K V W Y : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Y] [Module K Y]

theorem rank_on (f : V →ₗ[K] W) (L : Submodule K V) [FiniteDimensional K L] :
    finrank K (L.map f) + finrank K (L ⊓ LinearMap.ker f : Submodule K V) = finrank K L := by
  have he := (f.comp L.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    (Submodule.equivMapOfInjective L.subtype L.subtype_injective _).finrank_eq,
    Submodule.map_comap_eq,Submodule.range_subtype] at he
  exact he

theorem rank_on_eq {f : V →ₗ[K] W} {g : V →ₗ[K] Y} (hk : LinearMap.ker f = LinearMap.ker g)
    (L : Submodule K V) [FiniteDimensional K L] : finrank K (L.map f) = finrank K (L.map g) := by
  have h := rank_on f L
  rw [hk,← rank_on g L] at h
  exact Nat.add_right_cancel h

theorem rank_on_injective {f : V →ₗ[K] W} (hf : Function.Injective f)
    (L : Submodule K V) : finrank K (L.map f) = finrank K L :=
  (Submodule.equivMapOfInjective f hf L).finrank_eq.symm

end Rank

abbrev Plane := Submodule ℚ (ℚ × ℚ)

def slope (t : ℚ) : Plane := Submodule.span ℚ {(1,t)}
def vertical : Plane := Submodule.span ℚ {(0,1)}

@[simp] theorem dim_slope (t : ℚ) : finrank ℚ (slope t) = 1 :=
  finrank_span_singleton (by simp)

@[simp] theorem dim_vertical : finrank ℚ vertical = 1 :=
  finrank_span_singleton (by simp)

@[simp] theorem dim_plane : finrank ℚ (⊤ : Plane) = 2 := by
  simp [finrank_prod]

theorem plane_dim_le (E : Plane) : finrank ℚ E ≤ 2 :=
  (Submodule.finrank_mono (le_top (a := E))).trans_eq dim_plane

theorem plane_cases (E : Plane) :
    E = ⊥ ∨ (∃ t : ℚ, E = slope t) ∨ E = vertical ∨ E = ⊤ := by
  by_cases h : E = ⊥
  · exact .inl h
  by_cases h' : 2 ≤ finrank ℚ E
  · exact .inr (.inr (.inr (Submodule.eq_of_le_of_finrank_le le_top (dim_plane.trans_le h'))))
  obtain ⟨⟨x,y⟩,he,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hspan : E = Submodule.span ℚ {(x,y)} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
    rw [finrank_span_singleton hne]
    omega
  by_cases hx : x = 0
  · subst x
    have hy : y ≠ 0 := fun h => hne (Prod.ext rfl h)
    right; right; left
    rw [hspan,vertical,← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hy)
      ((0,1) : ℚ × ℚ)]
    simp [Prod.smul_mk]
  · right; left
    refine ⟨y/x,?_⟩
    rw [hspan,slope,← Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hx)
      ((1,y/x) : ℚ × ℚ)]
    simp [Prod.smul_mk,mul_div_cancel₀ _ hx]

def Block.single (i : Sensor) : Block := ⟨{i},Finset.singleton_nonempty i⟩

@[simp] theorem Block.single_val (i : Sensor) : (Block.single i).val = {i} := rfl

theorem Block.single_injective : Function.Injective Block.single := by
  intro i j h
  simpa using congrArg Subtype.val h

theorem Block.cases (S : Block) : (∃ i, S = Block.single i) ∨ 1 < S.val.card := by
  by_cases h : S.val.card = 1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h
    exact Or.inl ⟨i,Subtype.ext hi⟩
  · have := S.property.card_pos
    exact Or.inr (by omega)

namespace Model
variable (M : Model)

/-- The contribution to the equations of a single reading. -/
def localA (i : Sensor) : Vec (M.m i) →ₗ[ℝ] M.EquationSpace :=
  M.A.comp (LinearMap.single ℝ (fun j => Vec (M.m j)) i)

@[simp] theorem range_localA (i : Sensor) : (M.localA i).range = M.U i := rfl

theorem localA_mem (i : Sensor) (x : Vec (M.m i)) : M.localA i x ∈ M.U i := ⟨x,rfl⟩

theorem sum_localA (x : Readings M.m) : ∑ i, M.localA i (x i) = M.A x := by
  change ∑ i, M.A (Pi.single i (x i)) = M.A x
  rw [← map_sum]
  congr 1
  funext j
  simp [Finset.sum_apply,Finset.sum_pi_single]

theorem common_le (S : Block) {i : Sensor} (hi : i ∈ S.val) : M.common S ≤ M.U i :=
  iInf₂_le i hi

@[simp] theorem common_single (i : Sensor) : M.common (Block.single i) = M.U i := by
  simp [common]

theorem cutRank_single (i : Sensor) : M.cutRank {i} =
    finrank ℝ (LinearMap.range M.B ⊓ M.U i : Submodule ℝ M.EquationSpace) := by
  have he : (⨆ j ∈ ({i} : Finset Sensor), M.U j) = M.U i := by simp
  rw [M.cutRank_eq,he]

theorem rank_D_U (i : Sensor) :
    finrank ℝ ((M.U i).map M.D) + M.cutRank {i} = finrank ℝ (M.U i) := by
  have h := rank_on M.D (M.U i)
  rw [M.ker_D,inf_comm,← M.cutRank_single] at h
  exact h

/-- The space of pairs in (2.8). -/
def stars : Submodule ℝ (M.EquationSpace × M.EquationSpace) where
  carrier := M.mixedPairs
  zero_mem' := ⟨zero_mem _,zero_mem _,by simp⟩
  add_mem' := by
    rintro ⟨x,y⟩ ⟨u,v⟩ ⟨hx,hy,hxy⟩ ⟨hu,hv,huv⟩
    exact ⟨add_mem hx hu,add_mem hy hv,by
      change x + u + (y + v) ∈ M.U 2
      rw [add_add_add_comm]
      exact add_mem hxy huv⟩
  smul_mem' := by
    rintro r ⟨x,y⟩ ⟨hx,hy,hxy⟩
    exact ⟨(M.U 0).smul_mem r hx,(M.U 1).smul_mem r hy,by
      change r • x + r • y ∈ M.U 2
      rw [← smul_add]
      exact (M.U 2).smul_mem _ hxy⟩

def pencil (c : ℚ × ℚ) : M.stars →ₗ[ℝ] M.EquationSpace :=
  LinearMap.comp ((c.1 : ℝ) • LinearMap.fst ℝ M.EquationSpace M.EquationSpace +
    (c.2 : ℝ) • LinearMap.snd ℝ M.EquationSpace M.EquationSpace) M.stars.subtype

theorem pencil_apply (c : ℚ × ℚ) (p : M.stars) :
    M.pencil c p = (c.1 : ℝ) • p.val.1 + (c.2 : ℝ) • p.val.2 := rfl

theorem pencil_le {c : ℚ × ℚ} {E : Plane} (hc : c ∈ E) :
    LinearMap.range (M.pencil c) ≤ M.mixed E := by
  rintro _ ⟨p,rfl⟩
  exact Submodule.subset_span ⟨c,hc,p.val,p.property,rfl⟩

theorem mixed_le_iff (E : Plane) (L : Submodule ℝ M.EquationSpace) :
    M.mixed E ≤ L ↔ ∀ c ∈ E, LinearMap.range (M.pencil c) ≤ L := by
  refine ⟨fun h _ hc => (M.pencil_le hc).trans h,fun h => Submodule.span_le.mpr ?_⟩
  rintro _ ⟨c,hc,p,hp,rfl⟩
  exact h c hc (LinearMap.mem_range_self (M.pencil c) ⟨p,hp⟩)

theorem mixed_mono {E E' : Plane} (h : E ≤ E') : M.mixed E ≤ M.mixed E' :=
  (M.mixed_le_iff _ _).mpr fun _ hc => M.pencil_le (h hc)

@[simp] theorem mixed_bot : M.mixed ⊥ = ⊥ := by
  refine eq_bot_iff.mpr ((M.mixed_le_iff _ _).mpr ?_)
  rintro c hc _ ⟨p,rfl⟩
  rw [Submodule.mem_bot] at hc
  simp [pencil_apply,hc]

theorem mixed_line (c : ℚ × ℚ) :
    M.mixed (Submodule.span ℚ {c}) = LinearMap.range (M.pencil c) := by
  refine le_antisymm ((M.mixed_le_iff _ _).mpr ?_)
    (M.pencil_le (Submodule.subset_span (Set.mem_singleton c)))
  rintro d hd _ ⟨p,rfl⟩
  obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp hd
  refine ⟨(r : ℝ) • p,?_⟩
  rw [map_smul,pencil_apply,pencil_apply]
  simp [smul_add,mul_smul]

theorem quotientRank_with {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    {q : M.EquationSpace →ₗ[ℝ] Y} (hq : LinearMap.ker q = LinearMap.range M.B)
    (J : Finset Block) (E : Plane) :
    M.quotientRank J E = finrank ℝ ((M.mixed E ⊔ ⨆ S ∈ J, M.common S).map q) :=
  rank_on_eq (M.ker_D.trans hq.symm) _

@[simp] theorem quotientRank_empty (E : Plane) :
    M.quotientRank ∅ E = finrank ℝ ((M.mixed E).map M.D) := by
  have he : (⨆ S ∈ (∅ : Finset Block), M.common S) = ⊥ := by simp
  rw [quotientRank,he,sup_bot_eq]

@[simp] theorem quotientRank_one (S : Block) :
    M.quotientRank {S} ⊥ = finrank ℝ ((M.common S).map M.D) := by
  have he : (⨆ T ∈ ({S} : Finset Block), M.common T) = M.common S := by simp
  rw [quotientRank,he,mixed_bot,bot_sup_eq]

theorem quotientRank_mono {I J : Finset Block} {E E' : Plane} (h : I ⊆ J) (h' : E ≤ E') :
    M.quotientRank I E ≤ M.quotientRank J E' := by
  unfold quotientRank
  apply Submodule.finrank_mono
  apply Submodule.map_mono
  exact sup_le_sup (M.mixed_mono h') (iSup₂_le fun S hi => le_iSup₂ (f := fun T (_ : T ∈ J) => M.common T) S (h hi))

end Model
end ThreeSensors
