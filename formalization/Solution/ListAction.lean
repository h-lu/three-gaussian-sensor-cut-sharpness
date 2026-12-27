module

public import Solution.ListChoice
public import Solution.Products

/-! Translated lists on independent sums. Adding a small independent
sample preserves list entropy after giving the added sample. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors.Asymp.Setting
variable {M : Model} {a : Triple} (P : Setting M a) (j : Sensor)
  (D : Stage → Offsets M j) {U V : Sample P.W}
  (x : ∀ i, U.I i → Vec (M.m j)) (y : ∀ i, V.I i → Vec (M.m j))

theorem reads_rel (i : Stage) (ω : P.W.Ω) (t u : U.I i) :
    (P.reads j D x).rel i ω t u ↔
    ∀ w ∈ D i, P.send j i (x i t + w i) ω = P.send j i (x i u + w i) ω :=
  P.entries_rel j (D i) x i ω t u

theorem ker_reads : Label.ker x ≤ P.reads j D x := fun i => P.ker_entries j (D i) x i

theorem reads_le (hz : ∀ i, 0 ∈ D i) : P.reads j D x ≤ P.localLabel j x :=
  fun i => P.entries_le j (D i) x (hz i) i

theorem send_move (w : M.X) (i : Stage) (v : Vec (M.m j)) (ω : M.Trial) :
    P.send j i v (M.move w ω) = P.send j i (M.reading j w + v) ω := by
  simp only [send,Model.move,map_add,add_assoc]

theorem shift_reads (w : Stage → M.X) : P.shift w (P.reads j D x) =
    P.reads j D (fun i t => x i t + M.reading j (w i)) := by
  apply Label.ext
  intro i ω t u
  refine (P.reads_rel j D x i (M.move (w i) ω) t u).trans (Iff.trans ?_
    (P.reads_rel j D (fun i t => x i t + M.reading j (w i)) i ω t u).symm)
  apply forall_congr'
  intro v
  apply forall_congr'
  intro _
  erw [P.send_move,P.send_move,← add_assoc,← add_assoc,
    add_comm (M.reading j _) (x i t),add_comm (M.reading j _) (x i u)]

include P in
theorem small_lift {u : Stage → Vec (M.m j)} (hu : Tendsto u along (𝓝 0)) :
    ∃ w : Stage → M.X, Tendsto w along (𝓝 0) ∧ ∀ i, M.reading j (w i) = u i := by
  obtain ⟨g,_,h⟩ := lift_on (M.reading j) ⊤
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr (P.valid.2.2.2.2.1 j)] at h
  exact ⟨_,tendsto_map_zero hu g,fun i => h _ trivial⟩

theorem reads_shift_h {u : Stage → Vec (M.m j)} (hu : Tendsto u along (𝓝 0)) :
    (P.reads j D (fun i t => x i t + u i)).H = (P.reads j D x).H := by
  obtain ⟨w,hw,he⟩ := P.small_lift j hu
  have h := P.shift_h hw (P.reads j D x) ⊤
  rw [P.shift_top,P.shift_reads,Label.h_top,Label.h_top] at h
  simpa only [he] using h

def sumReads : Label (U.prod V) :=
  P.reads j D (fun i t => x i t.1 + y i t.2)

theorem sumReads_slice (v : ∀ i, V.I i) :
    (P.sumReads j D x y).slice v =
      P.reads j D (fun i t => x i t + y i (v i)) := by
  apply Label.ext
  intro i ω t u
  exact (P.reads_rel j D (U := U.prod V) (fun i r => x i r.1 + y i r.2) i ω
    (t,v i) (u,v i)).trans (P.reads_rel j D (fun i t => x i t + y i (v i)) i ω t u).symm

theorem sumReads_swap : (P.sumReads j D x y).swap = P.sumReads j D y x := by
  apply Label.ext
  intro i ω t u
  refine (P.reads_rel j D (U := U.prod V) (fun i r => x i r.1 + y i r.2) i ω
    t.swap u.swap).trans (Iff.trans ?_
    (P.reads_rel j D (U := V.prod U) (fun i r => y i r.1 + x i r.2) i ω t u).symm)
  simp only [add_comm (x i _) (y i _)]
  rfl

theorem sumReads_lower (hy : Tiny y) :
    (P.reads j D x).H ≤ (P.sumReads j D x y).H := by
  have he : (P.sumReads j D x y).h (Label.right U ⊥) = (P.reads j D x).H := by
    apply Label.fix_right
    intro v
    rw [P.sumReads_slice,Label.h_top]
    exact P.reads_shift_h j D x (hy.choose v)
  exact he.ge.trans (Label.h_le_H _ _)

theorem sumReads_predict {A : Label U} {B : Label V}
    (hx : P.W.Controlled x) (hy : P.W.Controlled y)
    (hm : ∀ i t, x i t ∈ M.visible a j) (hn : ∀ i t, y i t ∈ M.visible a j)
    (ha : P.Predictable j D x A) (hb : P.Predictable j D y B) :
    (P.sumReads j D x y).h (A.prod B) = 0 := by
  apply Label.tensor_zero
  · intro v
    rw [P.sumReads_slice]
    exact ha _ (fun i => hn i _) (hy.radius.mono (fun _ hi => hi _))
  · intro u
    rw [P.sumReads_swap,P.sumReads_slice]
    exact hb _ (fun i => hm i _) (hx.radius.mono (fun _ hi => hi _))

end ThreeSensors.Asymp.Setting
