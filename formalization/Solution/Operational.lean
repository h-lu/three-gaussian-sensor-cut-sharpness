module

public import Solution.Achievability
public import Solution.Vertices
public import Solution.FreePrice
public import Solution.SpectralLower

/-! Consequences of uniform achievability, including the full priced limit
on an intersecting face and both special-maximum operational equalities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Module Filter
open scoped Topology ENNReal
namespace ThreeSensors
namespace Model
variable {M : Model} {p a : Triple}

theorem Valid.program_cuts (h : M.Valid) : M.program ⊆ M.cuts :=
  h.program_mse.trans h.full_subset_cuts

theorem Valid.cuts_of_vertices (h : M.Valid) (hv : M.cuts.extremePoints ℝ ⊆ M.program) :
    M.full M.MSE = M.cuts := Set.Subset.antisymm h.full_subset_cuts
  (((M.cuts_subset_program_iff).mpr hv).trans h.program_mse)

theorem Valid.face_limit (h : M.Valid) (hp : 0 ≤ p) (hf : (M.face p ∩ M.program).Nonempty) :
    Tendsto (M.normalizedCost p) atTop (𝓝 (ENNReal.ofReal (M.cutMinimum p))) := by
  obtain ⟨a,ha,hb⟩ := hf
  exact h.price_face_limit hp ha (h.program_mse hb)

theorem Valid.face_eq (h : M.Valid) (hp : 0 ≤ p) (hf : (M.face p ∩ M.program).Nonempty) :
    M.lowerCost p = ENNReal.ofReal (M.cutMinimum p) :=
  (h.face_limit hp hf).liminf_eq

theorem Valid.free_price (h : M.Valid) (hp : 0 ≤ p) (hz : ∃ k, p k = 0) :
    M.lowerCost p = ENNReal.ofReal (M.cutMinimum p) ↔ (M.face p ∩ M.program).Nonempty :=
  ⟨h.free_face hp hz,h.face_eq hp⟩

theorem Valid.free_gap (h : M.Valid) (hp : 0 ≤ p) (hz : ∃ k, p k = 0)
    (hn : ¬(M.face p ∩ M.program).Nonempty) :
    ENNReal.ofReal (M.cutMinimum p) < M.lowerCost p :=
  (h.cutMinimum_le_lowerCost hp).lt_of_ne fun e => hn (h.free_face hp hz e.symm)

end Model

namespace Spectral
variable {m : ℕ} {μ : Measure (Vec m × Vec m)} {Γ : End ℝ (Vec m)}
local notation "N" => spectralModel μ Γ
variable (hg : Function.Bijective Γ)
  (hi : Function.Bijective (Γ - (LinearMap.id : End ℝ (Vec m))))
  (hμ : IsGaussian μ) (hs : μ.support = Set.univ)

include hμ hs in
theorem uniform (Γ : End ℝ (Vec m)) :
    (spectralModel μ Γ).program ⊆ (spectralModel μ Γ).full (spectralModel μ Γ).Uniform := by
  obtain ⟨h,h₁,h₂⟩ := centerPair m μ Γ hμ hs
  rw [(h₁.regions h₂).2.2.2.2.1]
  exact h.program_uniform

include hμ hs in
theorem mse (Γ : End ℝ (Vec m)) :
    (spectralModel μ Γ).program ⊆ (spectralModel μ Γ).full (spectralModel μ Γ).MSE := by
  obtain ⟨h,h₁,h₂⟩ := centerPair m μ Γ hμ hs
  rw [(h₁.regions h₂).1]
  exact h.program_mse

include hμ hs in
theorem seq_cuts (Γ : End ℝ (Vec m)) :
    (spectralModel μ Γ).sequential (spectralModel μ Γ).MSE ⊆ (spectralModel μ Γ).cuts := by
  obtain ⟨h,h₁,h₂⟩ := centerPair m μ Γ hμ hs
  rw [(h₁.regions h₂).2.1]
  exact h.sequential_subset_cuts

include hg hi hμ hs in
theorem full_of_dim (hd : 2 * maxMultiplicity Γ ≤ m) : (N).full (N).MSE = (N).cuts :=
  Set.Subset.antisymm (((N).full_subset_sequential _).trans (seq_cuts hμ hs Γ))
    (((cuts_subset_program μ hg hi).mpr hd).trans (mse hμ hs Γ))

include hg hi hμ hs in
theorem special_mse_eq (hx : SpecialMax Γ) (hd : maxMultiplicity Γ ≤ 2) :
    (N).full (N).MSE = (N).sequential (N).MSE ∧ (N).sequential (N).MSE = (N).program := by
  have h₁ := special_mse μ hg hi hμ hs hx hd
  have h₂ := mse hμ hs Γ
  have h₃ := (N).full_subset_sequential (N).MSE
  exact ⟨Set.Subset.antisymm h₃ (h₁.trans h₂),Set.Subset.antisymm h₁ (h₂.trans h₃)⟩

include hg hi hμ hs in
theorem special_ae_eq (hx : SpecialMax Γ) :
    (N).full (N).AlmostSure = (N).sequential (N).AlmostSure ∧
    (N).sequential (N).AlmostSure = (N).program := by
  have h₁ := special_ae μ hg hi hμ hs hx
  have h₂ := (uniform hμ hs Γ).trans (N).full_uniform_subset_ae
  have h₃ := (N).full_subset_sequential (N).AlmostSure
  exact ⟨Set.Subset.antisymm h₃ (h₁.trans h₂),Set.Subset.antisymm h₁ (h₂.trans h₃)⟩

end Spectral
end ThreeSensors
