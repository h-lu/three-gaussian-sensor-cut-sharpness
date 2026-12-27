module

public import Solution.ResidualRelation
public import Solution.TwoReports

/-! A linear sufficient condition for three tight singletons. Matching
two directions with the same third reading handles the possible
two-dimensional obstruction to a common coordinate basis. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model
open ThreeSensors.Relation
variable (M : Model)

def privateImage (i : Sensor) := (M.variations {i}).map M.F

def Directional : Prop :=
  ∀ x : M.X, ∃ b : Sensor → Vec M.s, (∀ i, b i ∈ M.privateImage i) ∧
    (∀ i, M.reading i x = 0 → b i = 0) ∧ ∑ i, b i = M.F x

def Match : Prop :=
  ∀ x y : M.X, M.reading 0 x = 0 → M.reading 1 y = 0 → M.reading 2 x = M.reading 2 y →
    ∃ v ∈ M.privateImage 2, M.F x - v ∈ M.privateImage 1 ∧ M.F y - v ∈ M.privateImage 0

theorem two_vanish {i j k : Sensor} (h : ∀ l : Sensor, l ≠ k → l = i ∨ l = j) :
    ((M.reading i).ker ⊓ (M.reading j).ker : Submodule ℝ M.X).map M.F ≤ M.privateImage k := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨x,(M.mem_variations_iff _ _).mpr ?_,rfl⟩
  intro l hl
  rcases h l (by simpa using hl) with rfl|rfl
  · exact hx.1
  · exact hx.2

variable {M}
namespace Directional

theorem first (h : M.Directional) :
    (M.reading 0).ker.map M.F ≤ M.privateImage 1 ⊔ M.privateImage 2 := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,hb,hz,he⟩ := h x
  rw [Fin.sum_univ_three,hz 0 hx,zero_add] at he
  exact Submodule.mem_sup.mpr ⟨_,hb _,_,hb _,he⟩

theorem second (h : M.Directional) :
    (M.reading 1).ker.map M.F ≤ M.privateImage 0 ⊔ M.privateImage 2 := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,hb,hz,he⟩ := h x
  rw [Fin.sum_univ_three,hz 1 hx,add_zero] at he
  exact Submodule.mem_sup.mpr ⟨_,hb _,_,hb _,he⟩

theorem third (h : M.Directional) :
    (M.reading 2).ker.map M.F ≤ M.privateImage 0 ⊔ M.privateImage 1 := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,hb,hz,he⟩ := h x
  rw [Fin.sum_univ_three,hz 2 hx,add_zero] at he
  exact Submodule.mem_sup.mpr ⟨_,hb _,_,hb _,he⟩

theorem all (h : M.Directional) : (⊤ : Submodule ℝ M.X).map M.F ≤
    M.privateImage 0 ⊔ M.privateImage 1 ⊔ M.privateImage 2 := by
  rintro _ ⟨x,_,rfl⟩
  obtain ⟨b,hb,_,he⟩ := h x
  rw [Fin.sum_univ_three] at he
  exact Submodule.mem_sup.mpr ⟨_,Submodule.mem_sup.mpr ⟨_,hb _,_,hb _,rfl⟩,_,hb _,he⟩

theorem third_report (h : M.Directional) (hp : M.Match) (hv : M.Valid) :
    ∃ g : Vec (M.m 2) →ₗ[ℝ] Vec M.s, g.range ≤ M.privateImage 2 ∧
      (∀ x, M.reading 0 x = 0 → M.reading 1 x = 0 → M.F x - g (M.reading 2 x) = 0) ∧
      (∀ x, M.reading 0 x = 0 → M.F x - g (M.reading 2 x) ∈ M.privateImage 1) ∧
      (∀ x, M.reading 1 x = 0 → M.F x - g (M.reading 2 x) ∈ M.privateImage 0) ∧
      ∀ x, M.F x - g (M.reading 2 x) ∈ M.privateImage 0 ⊔ M.privateImage 1 := by
  let q := M.reading 2
  let A := (M.reading 0).ker
  let B := (M.reading 1).ker
  let C := residual q M.F (M.privateImage 2)
  have hc : C (A ⊓ B) ⊥ ≤ C A (M.privateImage 1) ⊓ C B (M.privateImage 0) :=
    le_inf (residual_mono inf_le_left bot_le) (residual_mono inf_le_right bot_le)
  have ht : C A (M.privateImage 1) ⊔ C B (M.privateImage 0) ≤
      C ⊤ (M.privateImage 0 ⊔ M.privateImage 1) :=
    sup_le (residual_mono le_top le_sup_right) (residual_mono le_top le_sup_left)
  have he : domain (C A (M.privateImage 1)) ⊓ domain (C B (M.privateImage 0)) ≤
      domain (C A (M.privateImage 1) ⊓ C B (M.privateImage 0)) := by
    unfold C A B
    rw [dom_residual h.first,dom_residual h.second]
    rintro w ⟨⟨x,hx,hq⟩,⟨y,hy,hr⟩⟩
    obtain ⟨v,hv,h₁,h₂⟩ := hp x y hx hy (hq.trans hr.symm)
    exact mem_domain.mpr ⟨v,⟨hv,x,hx,hq,h₁⟩,hv,y,hy,hr,h₂⟩
  obtain ⟨g,hg,hA,hB,hT⟩ := four hc ht he
  have bound (x : M.X) := hT.residual_bound h.all (by rw [top_inf_eq]; exact h.third)
    (x := x) (Submodule.mem_top)
  refine ⟨g,?_,?_,?_,?_,fun x => (bound x).2⟩
  · rintro _ ⟨w,rfl⟩
    obtain ⟨x,rfl⟩ := hv.2.2.2.2.1 2 w
    exact (bound x).1
  · intro x hx hy
    have hu : (A ⊓ B : Submodule ℝ M.X).map M.F ≤ ⊥ ⊔ M.privateImage 2 := by
      rw [bot_sup_eq]
      exact M.two_vanish (by decide)
    have hk : ((A ⊓ B) ⊓ q.ker : Submodule ℝ M.X).map M.F ≤ ⊥ := by
      rintro _ ⟨y,⟨⟨h₀,h₁⟩,h₂⟩,rfl⟩
      have hz : y = 0 := by
        apply Subtype.ext
        funext i
        fin_cases i
        · exact h₀
        · exact h₁
        · exact h₂
      rw [hz,map_zero]
      exact Submodule.zero_mem _
    exact (hg.residual_bound hu hk (x := x) ⟨hx,hy⟩).2
  · exact fun x hx => (hA.residual_bound h.first (M.two_vanish (by decide)) (x := x) hx).2
  · exact fun x hx => (hB.residual_bound h.second (M.two_vanish (by decide)) (x := x) hx).2

end Directional
end ThreeSensors.Model
