module

public import Solution.PairMesh

/-! A two-parameter perturbation in the actual support. Each private
perturbation has the same effect on the target in these coordinates. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.Model
open PairMesh FD

structure RationalPair (M : Model) (o : Order3) (r : ℚ) (d l : ℕ) where
  u : PairMesh.Space d l →ₗ[ℝ] M.X
  v : PairMesh.Space d l →ₗ[ℝ] M.X
  privateU : ∀ x, M.reading o.j (u x) = 0
  privateV : ∀ x, M.reading o.i (v x) = 0
  target : ∀ x, M.F (u x) = M.F (v x)
  injective : Function.Injective (M.F.comp u)
  cancel : Function.Injective ((M.reading o.k).comp u - (M.reading o.k).comp v)
  ratio : ∀ x, M.reading o.k (v (x,0)) = (r : ℝ) • M.reading o.k (u (x,0))

namespace RationalPair
variable {M : Model} {o : Order3} {r : ℚ} {d l n : ℕ}
  (C : M.RationalPair o r d l) {K h : ℝ} {c : M.Policy} {ω : M.Trial}

structure Bound (K : ℝ) : Prop where
  pos : 0 < K
  u : ∀ x, ‖C.u x‖ ≤ K * ‖x‖
  v : ∀ x, ‖C.v x‖ ≤ K * ‖x‖
  low : ∀ x, ‖x‖ ≤ K * ‖M.F (C.u x)‖

theorem bound : ∃ K : ℝ, C.Bound K := by
  obtain ⟨a,ha,h₁⟩ := upper_linear C.u
  obtain ⟨b,hb,h₂⟩ := upper_linear C.v
  obtain ⟨e,he,h₃⟩ := lower_linear (M.F.comp C.u) C.injective
  exact ⟨a+b+e,by positivity,
    fun x => (h₁ x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    fun x => (h₂ x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)),
    fun x => (h₃ x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))⟩

abbrev Sample (d l n : ℕ) := Index d l n × Index d l n

def shift (h : ℝ) (a : Sample d l n) : M.X := C.u (point h a.1) + C.v (point h a.2)

def loss (K h : ℝ) (c : M.Policy) (a : Sample d l n) (ω : M.Trial) :=
  (2*K/h)^2 * M.error c (M.move (C.shift h a) ω)^2

theorem good (hh : 0 < h) {a : Sample d l n} (ha : C.loss K h c a ω < 1) :
    2 * K * M.error c (M.move (C.shift h a) ω) < h := by
  unfold loss at ha
  rw [← mul_pow,div_mul_eq_mul_div] at ha
  apply (div_lt_one hh).mp
  nlinarith

theorem decode (hk : C.Bound K) (hh : 0 < h) (a b : Sample d l n)
    (h₃ : M.messages c (M.move (C.shift h a) ω) o.k =
      M.messages c (M.move (C.shift h b) ω) o.k)
    (h₁ : M.messages c (M.move (C.u (point h a.1)) ω) o.i =
      M.messages c (M.move (C.u (point h b.1)) ω) o.i)
    (h₂ : M.messages c (M.move (C.v (point h a.2)) ω) o.j =
      M.messages c (M.move (C.v (point h b.2)) ω) o.j)
    (ha : C.loss K h c a ω < 1) (hb : C.loss K h c b ω < 1) :
    point h a.1 + point h a.2 = point h b.1 + point h b.2 := by
  have hi (z : Sample d l n) : M.messages c (M.move (C.shift h z) ω) o.i =
      M.messages c (M.move (C.u (point h z.1)) ω) o.i := by
    apply same_local
    simp [shift,C.privateV]
  have hj (z : Sample d l n) : M.messages c (M.move (C.shift h z) ω) o.j =
      M.messages c (M.move (C.v (point h z.2)) ω) o.j := by
    apply same_local
    simp [shift,C.privateU]
  have hw : M.messages c (M.move (C.shift h a) ω) = M.messages c (M.move (C.shift h b) ω) := by
    funext i
    rcases o.cases i with rfl|rfl|rfl
    · rw [hi,hi,h₁]
    · rw [hj,hj,h₂]
    · exact h₃
  by_contra hne
  have ht := (sum_spacing hh hne).trans (hk.low _)
  have he (z : Sample d l n) :
      M.F (C.u (point h z.1 + point h z.2)) = M.F (C.shift h z) := by
    simp only [shift,map_add,C.target]
  rw [map_sub,map_sub,he,he] at ht
  linarith [ht.trans (mul_le_mul_of_nonneg_left (same_words_bound hw) hk.pos.le),
    C.good hh ha,C.good hh hb]

def chargeAt (c : M.Policy) (i : Sensor) {I : Type} [Fintype I] (y : I → M.X) (ω : M.Trial) :=
  avg (fun a => M.bits c i (M.move (y a) ω))

theorem entropy_le (c : M.Policy) (i : Sensor) {I : Type} [Fintype I] [Nonempty I]
    (y : I → M.X) (ω : M.Trial) :
    H (Setoid.ker (fun a => M.messages c (M.move (y a) ω) i)) ≤ log 2 * chargeAt c i y ω :=
  H_word (c.prefixFree i) (c.nonemptyWords i) (fun _ => c.send_mem i _)

def demand (r : ℚ) (d l : ℕ) : ℝ := (1 + 2*Draw.charge r) * (d+l : ℝ) + d
def factor (r : ℚ) : ℝ := 2+2*Draw.charge r

theorem pointwise (hk : C.Bound K) (hh : 0 < h) (hn : 0 < n) (c : M.Policy) (ω : M.Trial) :
    demand r d l * log n ≤ log 2 * weights r
      (chargeAt c o.i (fun a : Index d l n => C.u (point h a)) ω)
      (chargeAt c o.j (fun a : Index d l n => C.v (point h a)) ω)
      (chargeAt c o.k (C.shift (n := n) h) ω)
      + factor r * (log 2 + avg (fun a : Sample d l n => C.loss K h c a ω) *
        (2 * (d+l : ℝ) * log n)) := by
  let : NeZero n := ⟨hn.ne'⟩
  let L := Setoid.ker (fun a : Index d l n => M.messages c (M.move (C.u (point h a)) ω) o.i)
  let J := Setoid.ker (fun a : Index d l n => M.messages c (M.move (C.v (point h a)) ω) o.j)
  let W := Setoid.ker (fun a : Sample d l n => M.messages c (M.move (C.shift h a) ω) o.k)
  have ht := h_pair_test r (PairMesh.injective hh) _ _ C.cancel L J W (by
    intro a b e
    apply same_local
    rw [shift,shift,map_add,map_add]
    exact e) (p := fun a => C.loss K h c a ω) (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (C.decode hk hh)
  have hr := residual ((M.reading o.k).comp C.v - (r:ℝ) • (M.reading o.k).comp C.u)
    (fun x => sub_eq_zero.mpr (C.ratio x)) h hn
  have hw := weights_mono r (entropy_le c o.i (fun a : Index d l n => C.u (point h a)) ω)
    (entropy_le c o.j (fun a : Index d l n => C.v (point h a)) ω)
    (entropy_le c o.k (C.shift (n := n) h) ω)
  rw [weights_mul] at hw
  have he : log (Fintype.card (Index d l n)) = (d+l : ℝ) * log n := by
    rw [Fintype.card_prod,card_mesh,card_mesh,← pow_add,Nat.cast_pow,Real.log_pow,Nat.cast_add]
  rw [he,← mul_assoc 2 ((d:ℝ)+l)] at ht
  unfold demand factor
  dsimp only [L,J,W] at ht
  linarith only [ht,hr,hw]

end RationalPair
end ThreeSensors.Model
