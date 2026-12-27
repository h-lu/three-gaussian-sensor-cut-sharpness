module

public import Solution.PrivateData

/-! Information common to two independent observations vanishes.
Positive remaining information gives a pair of points in one fiber. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
namespace Label
variable {s : World} {U : Sample s} {P L A B : Label U}

theorem common_zero (hi : A.h L + B.h L ≤ (A ⊓ B).h L)
    (ha : P.h (A ⊓ L) = 0) (hb : P.h (B ⊓ L) = 0) : P.h L = 0 := by
  have h₁ := P.compare A L
  have h₂ := P.compare B L
  have h₃ := (A ⊓ B).triangle P L
  have h₄ := A.subadd B (P ⊓ L)
  exact le_antisymm (by linarith only [h₁,h₂,h₃,h₄,ha,hb,hi]) (P.nonneg _)

theorem pair_of_positive (h : 0 < P.h L) :
    ∃ i ω t u, L.rel i ω t u ∧ ¬ P.rel i ω t u := by
  by_contra! hn
  exact h.ne' (Label.h_zero (le_iff.mpr hn))

theorem witness (hp : 0 < P.h L) (ha : A.h L = 0) :
    ∃ i ω t u, L.rel i ω t u ∧ A.rel i ω t u ∧ ¬ P.rel i ω t u := by
  have he : 0 < P.h (A ⊓ L) := by
    have h := P.triangle A L
    rw [ha,zero_add] at h
    exact hp.trans_le h
  obtain ⟨i,ω,t,u,h,hn⟩ := pair_of_positive he
  exact ⟨i,ω,t,u,h.2,h.1,hn⟩

end Label

namespace Series
variable {s : World}

theorem full_scalar (X : Series s ℝ) (h : X.ent = finrank ℝ ℝ) :
    0 < X.value.h X.lab := by
  change 0 < X.ent
  rw [h,finrank_self,Nat.cast_one]
  exact zero_lt_one

theorem independent_forms (X : Series s (ℝ × ℝ))
    (h : X.ent = finrank ℝ (ℝ × ℝ)) {f g : (ℝ × ℝ) →ₗ[ℝ] ℝ}
    (hi : Function.Injective (f.prod g)) :
    (X.obs f).h X.lab + (X.obs g).h X.lab ≤ (X.obs f ⊓ X.obs g).h X.lab := by
  rw [← X.obs_pair]
  change (X.map f).ent + (X.map g).ent ≤ (X.map (f.prod g)).ent
  rw [X.ent_inj hi,h,finrank_prod,Nat.cast_add]
  exact add_le_add (X.map f).upper (X.map g).upper

end Series
end ThreeSensors.Asymp
