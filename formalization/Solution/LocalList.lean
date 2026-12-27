module

public import Solution.Diagonal

/-! Lists of local words. A list is fixed before the draw of center and
seeds. Its entries are deterministic translates of the same local code. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors.Asymp
open Series
namespace Setting
variable {M : Model} {a : Triple} (P : Setting M a) (j : Sensor)

abbrev Offsets (M : Model) (j : Sensor) := Finset (Stage → Vec (M.m j))

def Legal (M : Model) (a : Triple) (j : Sensor) (D : Offsets M j) : Prop :=
  0 ∈ D ∧ ∀ w ∈ D, Tendsto w along (𝓝 0) ∧ ∀ i, w i ∈ M.visible a j

theorem legal_zero : Legal M a j {0} :=
  ⟨Finset.mem_singleton_self _,by
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    exact ⟨tendsto_const_nhds,fun i => Submodule.zero_mem _⟩⟩

abbrev localGrid := grid P.W (M.visible a j)

def component (R : Submodule ℝ M.X) := (M.reading j).comp R.subtype

def kernelLocal (R : Submodule ℝ M.X) := (P.kernelTag R).map (component j R)

variable {U : Sample P.W} (D : Offsets M j) (x : ∀ i, U.I i → Vec (M.m j))

def entries : Label U :=
  Label.bundle (fun w : Stage → Vec (M.m j) =>
    P.localLabel j (fun i t => x i t + w i)) D

theorem entries_rel (i : Stage) (ω : P.W.Ω) (t u : U.I i) :
    (P.entries j D x).rel i ω t u ↔
    ∀ w ∈ D, P.send j i (x i t + w i) ω = P.send j i (x i u + w i) ω :=
  Label.bundle_rel _ _ _ _ _ _

theorem entries_le (h : 0 ∈ D) : P.entries j D x ≤ P.localLabel j x := by
  have he := Label.bundle_le (fun w : Stage → Vec (M.m j) =>
    P.localLabel j (fun i t => x i t + w i)) h
  simpa only [Pi.zero_apply,add_zero] using! he

theorem ker_entries : Label.ker x ≤ P.entries j D x := by
  intro i ω t u h
  have he : x i t = x i u := h
  exact (P.entries_rel _ _ _ _ _ _ _).mpr (by rw [he]; simp)

theorem entries_combine (hD : Legal M a j D) {u : Stage → Vec (M.m j)}
    (hu : Tendsto u along (𝓝 0)) (hm : ∀ i, u i ∈ M.visible a j) :
    ∃ E : Offsets M j, Legal M a j E ∧ P.entries j E x =
      P.entries j D x ⊓ P.entries j D (fun i t => x i t + u i) := by
  classical
  let E := D ∪ D.image (fun w => u+w)
  have he : Legal M a j E := by
    refine ⟨Finset.mem_union_left _ hD.1,?_⟩
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact hD.2 _ hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hw
    have hh := hD.2 _ hv
    exact ⟨by simpa using! hu.add hh.1,fun i => (M.visible a j).add_mem (hm _) (hh.2 _)⟩
  refine ⟨E,he,?_⟩
  unfold entries E Label.bundle
  rw [Finset.inf_union,Finset.inf_image]
  simp only [Function.comp_def,Pi.add_apply,add_assoc]

theorem entries_bound {ε : ℝ} (he : 0 < ε) :
    ∃ D : Offsets M j, Legal M a j D ∧ ∀ u : Stage → Vec (M.m j),
      Tendsto u along (𝓝 0) → (∀ i, u i ∈ M.visible a j) →
      (P.entries j D (fun i t => x i t + u i)).h (P.entries j D x) < ε := by
  let R := {y : ℝ | ∃ D : Offsets M j, Legal M a j D ∧ (P.entries j D x).H = y}
  have hb : BddAbove R := ⟨(Label.ker x).H,by
    rintro _ ⟨D,_,rfl⟩
    exact Label.H_anti (P.ker_entries j D x)⟩
  have hn : R.Nonempty := ⟨_,{0},legal_zero j,rfl⟩
  obtain ⟨y,⟨D,hd,rfl⟩,hy⟩ := exists_lt_of_lt_csSup hn (sub_lt_self (sSup R) he)
  refine ⟨D,hd,fun u hu hm => ?_⟩
  obtain ⟨E,hE,h⟩ := P.entries_combine j D x hd hu hm
  have hc : (P.entries j E x).H ≤ sSup R := le_csSup hb ⟨E,hE,rfl⟩
  rw [h] at hc
  rw [Label.h_eq,inf_comm]
  linarith

theorem entries_kernel (hD : Legal M a j D) {u : Stage → Vec (M.m j)}
    (hu : Tendsto u along (𝓝 0)) (hm : ∀ i, u i ∈ M.visible a j)
    {R : Submodule ℝ M.X} (hk : R ≤ M.F.ker) :
    (P.entries j D (fun i t => (P.kernelLocal j R).X i t + u i)).h
      (P.kernelLocal j R).lab = 0 := by
  let Y := grid P.W R
  have hy : ∀ i t, M.F (Y.X i t) = 0 :=
    fun i t => LinearMap.mem_ker.mp (hk ((full P.W R).X i t).property)
  refine le_antisymm ((Label.bundle_subadd _ _ _).trans ?_) (Label.nonneg _ _)
  apply Finset.sum_nonpos
  intro w hw
  have hn : Tendsto (fun i => u i + w i) along (𝓝 0) := by
    simpa using! hu.add (hD.2 w hw).1
  have he := P.local_predict Y.ctrl hy hn
    (fun i => (M.visible a j).add_mem (hm _) ((hD.2 w hw).2 i))
  simp only [← add_assoc] at he
  exact he.le

end Setting
end ThreeSensors.Asymp
