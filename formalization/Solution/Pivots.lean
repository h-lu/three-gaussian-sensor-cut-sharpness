module

public import Solution.Array

/-! At maximal matrix rank choose a kernel vector of maximal column rank.
Holding the pivot columns fixed gives an exact perturbation of this vector. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
namespace ThreeSensors.Blowup
variable {E F G : Type} [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
  [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]
  (L : G →ₗ[ℚ] E →ₗ[ℚ] F) {k : ℕ}

theorem maximize {ι : Type} (P : ι → Prop) (h : ∃ i, P i)
    (f : ι → ℕ) (n : ℕ) (hb : ∀ i, f i ≤ n) :
    ∃ i, P i ∧ ∀ j, P j → f j ≤ f i := by
  classical
  let T := fun m => ∃ i, P i ∧ f i = m
  obtain ⟨a,ha⟩ := h
  obtain ⟨i,hi,he⟩ := Nat.findGreatest_spec (P := T) (hb a) ⟨a,ha,rfl⟩
  exact ⟨i,hi,fun j hj => he.symm ▸ Nat.le_findGreatest (P := T) (hb j) ⟨j,hj,rfl⟩⟩

def Maximal (a : Fin k → Fin k → G) : Prop :=
  ∀ b : Fin k → Fin k → G, finrank ℚ (array L b).range ≤ finrank ℚ (array L a).range

def Largest (x : Fin k → E) : Prop :=
  ∀ (b : Fin k → Fin k → G) (y : Fin k → E), Maximal L b → array L b y = 0 →
    finrank ℚ (cols y) ≤ finrank ℚ (cols x)

theorem exists_largest (hn : ¬ ∃ a : Fin k → Fin k → G, Function.Injective (array L a)) :
    ∃ (a : Fin k → Fin k → G) (x : Fin k → E),
      Maximal L a ∧ array L a x = 0 ∧ Largest L x ∧ 0 < finrank ℚ (cols x) := by
  obtain ⟨a,_,ha⟩ := maximize (fun _ : Fin k → Fin k → G => True) ⟨0,trivial⟩
    (fun b => finrank ℚ (array L b).range) _ fun _ => LinearMap.finrank_range_le _
  let P := fun x : Fin k → E => ∃ b, Maximal L b ∧ array L b x = 0
  have hm : Maximal L a := fun b => ha b trivial
  obtain ⟨x,⟨b,hb,hx⟩,ht⟩ := maximize P ⟨0,a,hm,map_zero _⟩
    (fun x => finrank ℚ (cols x)) _ fun _ => Submodule.finrank_le _
  refine ⟨b,x,hb,hx,fun c y hc hy => ht y ⟨c,hc,hy⟩,?_⟩
  by_contra! he
  apply hn
  refine ⟨a,LinearMap.ker_eq_bot.mp (bot_unique ?_)⟩
  intro y hy
  have hd : finrank ℚ (cols y) = 0 := Nat.eq_zero_of_le_zero
    ((ht y ⟨a,hm,LinearMap.mem_ker.mp hy⟩).trans he)
  have heq : cols y = ⊥ := Submodule.finrank_eq_zero.mp hd
  change y = 0
  ext i
  exact (show y i ∈ (⊥ : Submodule ℚ E) from heq ▸ mem_cols y i)

theorem Maximal.contains {a : Fin k → Fin k → G} (ha : Maximal L a)
    {x : Fin k → E} (hx : array L a x = 0) :
    power (images L (cols x)) k ≤ (array L a).range := by
  intro z hz
  obtain ⟨b,hb,_⟩ := interpolate L (x := x) (j := id) (y := 0) rfl (map_zero _) hz
  rw [← hb]
  apply maximal_image _ _ _ hx
  intro c
  have hh := ha (c • a + b)
  rw [map_add,map_smul] at hh
  exact hh

theorem pivot_bound {ι : Type} {j : ι → Fin k} {a : Fin k → Fin k → G} {x : Fin k → E}
    (hs : Submodule.span ℚ (Set.range (x ∘ j)) = cols x)
    (ha : Maximal L a) (hx : array L a x = 0) (ht : Largest L x) :
    (power (images L (cols x)) k).comap (array L a) ⊓ (select j).ker ≤ power (cols x) k := by
  rintro y ⟨hy,hj⟩
  obtain ⟨b,hb,hyb⟩ := interpolate L hs (LinearMap.mem_ker.mp hj)
    (show array L a y ∈ power (images L (cols x)) k from hy)
  obtain ⟨c,hr,hc⟩ := ((generic_rank (array L a) (-array L b)).and
    (show ∀ᶠ c : ℚ in cofinite, c ≠ 0 from eventually_cofinite.mpr (by simp))).exists
  let d := c • a + -b
  let z := c • x + y
  have hd : Maximal L d := by
    intro f
    apply (ha f).trans
    unfold d
    rw [map_add,map_smul,map_neg]
    exact hr
  have hz : array L d z = 0 := by
    simp [d,z,hx,hb,hyb]
  have hle : cols x ≤ cols z := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : y (j i) = 0 := congrFun (LinearMap.mem_ker.mp hj) i
    apply ((cols z).smul_mem_iff hc).mp
    simpa only [z,Pi.add_apply,Pi.smul_apply,hi,add_zero,Function.comp_apply]
      using mem_cols z (j i)
  have he := Submodule.eq_of_le_of_finrank_le hle (ht d z hd hz)
  apply mem_power.mpr
  intro i
  have him : z i ∈ cols x := he.symm ▸ mem_cols z i
  simpa [z] using (cols x).sub_mem him ((cols x).smul_mem c (mem_cols x i))

end ThreeSensors.Blowup
