module

public import Solution.TwoChart
public import Solution.Cross
import Mathlib.Tactic.FinCases

/-! Three evaluations use the same seeds. The two extra evaluations
suppress one private perturbation each. Only the third encoder's words
at those evaluations need to be charged, and only at zero budget. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model.TwoChart
variable {M : Model} {o : Order3} {free : Bool} {g l d n : ℕ}
  (C : M.TwoChart o free g l d) {K h : ℝ} {c : M.Policy} {ω : M.Trial}

abbrev Index (g l d n : ℕ) := Mesh g n × Mesh l n × Mesh d n

def draw (h : ℝ) (a : Index g l d n) : Fin 3 → M.X :=
  let x := C.u (Mesh.point h a.1)
  let y := C.v (Mesh.point h a.2.1)
  let z := C.t (Mesh.point h a.2.2)
  ![x+y+z,x+z,y+z]

theorem draw_mem (h : ℝ) (a : Index g l d n) (s : Fin 3) :
    C.draw h a s ∈ M.side o.k free := by
  have hx := (C.hu (Mesh.point h a.1)).1
  have hy := (C.hv (Mesh.point h a.2.1)).1
  have hz := C.ht (Mesh.point h a.2.2)
  fin_cases s
  · exact add_mem (add_mem hx hy) hz
  · exact add_mem hx hz
  · exact add_mem hy hz

theorem draw_bound (hk : C.Bound K) (hh : 0 < h) (a : Index g l d n) (s : Fin 3) :
    ‖C.draw h a s‖ ≤ 3 * K * (h * n) := by
  have hx := (hk.u _).trans (mul_le_mul_of_nonneg_left (Mesh.norm_point hh.le a.1) hk.pos.le)
  have hy := (hk.v _).trans (mul_le_mul_of_nonneg_left (Mesh.norm_point hh.le a.2.1) hk.pos.le)
  have hz := (hk.t _).trans (mul_le_mul_of_nonneg_left (Mesh.norm_point hh.le a.2.2) hk.pos.le)
  have he : K * (h*n) + K * (h*n) ≤ 3 * K * (h*n) := by
    linarith [mul_nonneg hk.pos.le (mul_nonneg hh.le (Nat.cast_nonneg n))]
  fin_cases s
  · exact (norm_add_le_of_le (norm_add_le_of_le hx hy) hz).trans_eq (by ring)
  · exact (norm_add_le_of_le hx hz).trans he
  · exact (norm_add_le_of_le hy hz).trans he

theorem sep {e : ℕ} {x y : Mesh e n} {u v : M.X} (hh : 0 < h) (hp : 0 < K)
    {P : Vec M.s →ₗ[ℝ] Coords e} (hP : ∀ x, ‖P x‖ ≤ K * ‖x‖)
    (he : P (M.F u - M.F v) = Mesh.point h x - Mesh.point h y)
    (hu : 2 * K * M.error c (M.move u ω) < h)
    (hv : 2 * K * M.error c (M.move v ω) < h)
    (hw : M.messages c (M.move u ω) = M.messages c (M.move v ω)) : x = y := by
  by_contra hne
  have hle := Mesh.spacing hh hne
  rw [← he] at hle
  linarith [hle.trans ((hP _).trans (mul_le_mul_of_nonneg_left (same_words_bound hw) hp.le))]

def slots (free : Bool) : Finset (Fin 5) := if free then {0,1} else Finset.univ
def who (o : Order3) : Fin 5 → Sensor := ![o.i,o.j,o.k,o.k,o.k]
def which : Fin 5 → Fin 3 := ![0,0,0,1,2]

theorem charge (o : Order3) (free : Bool) (a : Triple) :
    ∑ i : slots free, a (who o i) = a o.i + a o.j + 3 * sideCharge a o.k free := by
  rw [Finset.sum_coe_sort (slots free) (fun i => a (who o i))]
  cases free
  · simp [slots,Fin.sum_univ_succ,who,sideCharge]
    ring
  · simp [slots,who,sideCharge]

theorem inject (hk : C.Bound K) (hh : 0 < h) (a b : Index g l d n)
    (ha : ∀ s, 2 * K * M.error c (M.move (C.draw h a s) ω) < h)
    (hb : ∀ s, 2 * K * M.error c (M.move (C.draw h b s) ω) < h)
    (hw : ∀ i : slots free,
      M.messages c (M.move (C.draw h a (which i)) ω) (who o i) =
      M.messages c (M.move (C.draw h b (which i)) ω) (who o i)) : a = b := by
  let w (a : Index g l d n) s := M.messages c (M.move (C.draw h a s) ω)
  have hi : w a 0 o.i = w b 0 o.i := hw ⟨0,by cases free <;> simp [slots]⟩
  have hj : w a 0 o.j = w b 0 o.j := hw ⟨1,by cases free <;> simp [slots]⟩
  have hk' (s) : w a s o.k = w b s o.k := by
    cases free
    · fin_cases s
      · exact hw ⟨2,by simp [slots]⟩
      · exact hw ⟨3,by simp [slots]⟩
      · exact hw ⟨4,by simp [slots]⟩
    · apply same_local
      rw [(M.side_of_free _ _).mp (C.draw_mem _ _ _),(M.side_of_free _ _).mp (C.draw_mem _ _ _)]
  have hall : w a 0 = w b 0 := by
    funext i
    rcases o.cases i with rfl|rfl|rfl
    · exact hi
    · exact hj
    · exact hk' _
  have ht : a.2.2 = b.2.2 := by
    refine sep hh hk.pos hk.r ?_ (ha 0) (hb 0) hall
    rw [map_sub]
    exact congrArg₂ (· - ·) (C.rt _ _ _) (C.rt _ _ _)
  have hi' (x : Index g l d n) : w x 1 o.i = w x 0 o.i := by
    apply same_local
    have hy : M.reading o.i (C.v (Mesh.point h x.2.1)) = 0 := (C.hv _).2
    simp [draw,map_add,hy]
  have hj' (x : Index g l d n) : w x 2 o.j = w x 0 o.j := by
    apply same_local
    have hx : M.reading o.j (C.u (Mesh.point h x.1)) = 0 := (C.hu _).2
    simp [draw,map_add,hx]
  have hu : w a 1 = w b 1 := by
    funext i
    rcases o.cases i with rfl|rfl|rfl
    · rw [hi',hi',hi]
    · apply same_local
      have hx (x : Coords g) : M.reading o.j (C.u x) = 0 := (C.hu _).2
      simp [draw,map_add,hx,ht]
    · exact hk' _
  have hv : w a 2 = w b 2 := by
    funext i
    rcases o.cases i with rfl|rfl|rfl
    · apply same_local
      have hy (y : Coords l) : M.reading o.i (C.v y) = 0 := (C.hv _).2
      simp [draw,map_add,hy,ht]
    · rw [hj',hj',hj]
    · exact hk' _
  refine Prod.ext (sep hh hk.pos hk.p ?_ (ha 1) (hb 1) hu)
    (Prod.ext (sep hh hk.pos hk.q ?_ (ha 2) (hb 2) hv) ht)
  · simp [draw,map_sub,map_add,C.pu,ht]
  · simp [draw,map_sub,map_add,C.qv,ht]

end ThreeSensors.Model.TwoChart
