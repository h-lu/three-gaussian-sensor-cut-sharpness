module

public import Solution.RationalChange

/-! Entropy on an independent pair of finite perturbations. The third
reading consists of a rational combination and a lower-rank remainder. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD

variable {I E F : Type} [Fintype I] [Nonempty I]
  [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

def weights (r : ℚ) (x y z : ℝ) :=
  (1+Draw.charge r) * (x+y) + (1+2*Draw.charge r) * z

theorem weights_mono (r : ℚ) {x y z x' y' z' : ℝ}
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    weights r x y z ≤ weights r x' y' z' := by
  have := Draw.charge_nonneg r
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity))
    (mul_le_mul_of_nonneg_left hz (by positivity))

theorem weights_mul (r : ℚ) (x y z a : ℝ) :
    weights r (a*x) (a*y) (a*z) = a * weights r x y z := by unfold weights; ring

theorem h_pair_test (r : ℚ) {v : I → E} (hv : Function.Injective v)
    (C D : E →ₗ[ℝ] F) (hc : Function.Injective (C-D))
    (L K : Setoid I) (W : Setoid (I × I))
    (hw : Setoid.ker (fun w : I × I => C (v w.1) + D (v w.2)) ≤ W)
    {p : I × I → ℝ} (hp : ∀ i, 0 ≤ p i)
    (ht : ∀ i j : I × I, W i j → L i.1 j.1 → K i.2 j.2 → p i < 1 → p j < 1 →
      v i.1 + v i.2 = v j.1 + v j.2) :
    (2+2*Draw.charge r) * log (Fintype.card I) ≤ weights r (H L) (H K) (H W)
      + H (Setoid.ker (fun i => (D - (r:ℝ) • C) (v i)))
      + (2+2*Draw.charge r) * (log 2 + avg p * (2 * log (Fintype.card I))) := by
  let X : Draw E := ⟨I,v,L⟩
  let Y : Draw E := ⟨I,v,K⟩
  let S := Setoid.ker (fun i : I × I => v i.1 + v i.2)
  let R := Setoid.ker (fun i : I × I => C (v i.1) + D (v i.2))
  let A := D - (r:ℝ) • C
  let B := Setoid.ker (fun i : I × I => v i.1 + (r:ℝ) • v i.2)
  let T := Setoid.ker (fun i : I × I => A (v i.2))
  have hx : X.ent = log (Fintype.card I) - H L := by
    change H (Setoid.ker v ⊓ L) - H L = _
    rw [Setoid.ker_eq_bot_iff.mpr hv,bot_inf_eq,H_bot]
  have hy : Y.ent = log (Fintype.card I) - H K := by
    change H (Setoid.ker v ⊓ K) - H K = _
    rw [Setoid.ker_eq_bot_iff.mpr hv,bot_inf_eq,H_bot]
  have hf := h_fano S (W ⊓ L.prod K) hp
    (fun i j h => ht i j h.1 h.2.1 h.2.2)
  have hu := h_fano ⊥ (R ⊓ L.prod K) hp (by
    intro i j h hi hj
    have he := ht i j (hw h.1) h.2.1 h.2.2 hi hj
    have hr : C (v i.1) + D (v i.2) = C (v j.1) + D (v j.2) := h.1
    have hi' : v i.1 = v j.1 := by
      apply hc
      have hd := congrArg D he
      rw [map_add,map_add] at hd
      simp only [LinearMap.sub_apply]
      rw [← add_left_inj (D (v i.1) + D (v i.2))]
      calc
        _ = C (v i.1) + D (v i.2) := by abel
        _ = C (v j.1) + D (v j.2) := hr
        _ = _ := by rw [hd]; abel
    rw [hi'] at he
    exact Prod.ext (hv hi') (hv (add_left_cancel he)))
  have hn : log (Fintype.card (I × I)) = 2 * log (Fintype.card I) := by
    rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    ring
  rw [hn] at hf hu
  have hh : (X.plus Y).ent ≤ H W + (log 2 + avg p * (2 * log (Fintype.card I))) :=
    (h_triangle S W (L.prod K)).trans (add_le_add (h_le_H W _) hf)
  have hru : B ⊓ T ≤ R := by
    have e (a b : E) : C a + D b = C (a + (r:ℝ) • b) + A b := by
      simp only [A,LinearMap.sub_apply,LinearMap.smul_apply,map_add,map_smul]
      abel
    intro i j hij
    change C _ + D _ = C _ + D _
    rw [e,e]
    exact congrArg₂ (· + ·) (congrArg C hij.1) hij.2
  have hb := (h_anti (L.prod K) hru).trans
    ((h_subadd B T _).trans (add_le_add le_rfl (h_le_H T _)))
  have he : H T = H (Setoid.ker (fun i => A (v i))) := by
    unfold T
    rw [ker_snd (fun i => A (v i)),H_prod,H_top,zero_add]
  rw [he] at hb
  change _ ≤ (X.plus (Y.scale r)).ent + _ at hb
  have hlow := (h_triangle ⊥ R (L.prod K)).trans (add_le_add hb hu)
  rw [h,bot_inf_eq,H_bot,hn,H_prod] at hlow
  have hh' := X.rational_change Y r
  rw [hx,hy] at hh'
  unfold weights
  dsimp only [A] at hlow
  linarith only [hlow,hh',hh,mul_le_mul_of_nonneg_left hh (Draw.charge_nonneg r)]

end ThreeSensors.FD
