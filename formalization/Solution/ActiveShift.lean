module

public import Solution.KernelWords

/-! Entropic predictability under small prescribed shifts in the sum
of tight variation spaces, and its local consequences. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors.Asymp.Setting
variable {M : Model} {a : Triple} (P : Setting M a) {U : Sample P.W}
  {x : ∀ i, U.I i → M.X}

def Predicts (L : Label U) (R : Submodule ℝ M.X) : Prop :=
  ∀ w : Stage → M.X, Tendsto w along (𝓝 0) → (∀ i, w i ∈ R) → (P.shift w L).h L = 0

theorem predicts_sup {L : Label U} {R T : Submodule ℝ M.X}
    (hr : P.Predicts L R) (ht : P.Predicts L T) : P.Predicts L (R ⊔ T) := by
  intro w hw hm
  obtain ⟨f,g,hf,hg,h⟩ := split_subspaces R T
  let u := fun i => f (w i)
  let v := fun i => g (w i)
  have he : (fun i => u i + v i) = w := funext fun i => h (w i) (hm i)
  have hu := tendsto_map_zero hw f
  have hd := P.shift_h hu (P.shift v L) L
  rw [P.shift_shift,he,ht v (tendsto_map_zero hw g) (fun i => hg _)] at hd
  exact le_antisymm ((Label.transfer _ (P.shift u L) _).trans
    (by rw [hd,hr u hu (fun i => hf _),zero_add])) (Label.nonneg _ _)

theorem predicts_tight (hx : P.Controlled x) (hz : ∀ i t, M.F (x i t) = 0)
    {S : Finset Sensor} (hs : M.tight a S) :
    P.Predicts (P.words x Finset.univ) (M.variations S) := by
  intro w hw hm
  have he := P.shift_h hw (P.words x Finset.univ) (P.words x Sᶜ)
  have h : (P.words x Finset.univ).h (P.words x Sᶜ) = 0 := by
    rw [P.words_compl _ S,inf_comm,Label.chain,Label.self_h,inf_idem,
      P.tight_predict hx hz hs,add_zero]
  rw [P.outside_shift S hm,h] at he
  have ht : P.words x Finset.univ ≤ P.words x Sᶜ := by
    rw [P.words_compl _ S]
    exact inf_le_right
  exact le_antisymm ((Label.h_mono _ ht).trans_eq he) (Label.nonneg _ _)

theorem predicts_active (hx : P.Controlled x) (hz : ∀ i t, M.F (x i t) = 0) :
    P.Predicts (P.words x Finset.univ) (M.active a) := by
  classical
  have pred (T : Finset (Finset Sensor)) (hT : ∀ S ∈ T, M.tight a S) :
      P.Predicts (P.words x Finset.univ) (T.sup M.variations) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      intro w _ hm
      rw [show w = 0 from funext fun i => (Submodule.mem_bot ℝ).mp (hm i),P.shift_zero,
        Label.self_h]
    | @insert S T _ ih =>
      rw [Finset.sup_insert]
      exact P.predicts_sup (P.predicts_tight hx hz (hT S (Finset.mem_insert_self ..)))
        (ih fun Q hq => hT Q (Finset.mem_insert_of_mem hq))
  let T := Finset.univ.filter (M.tight a)
  have he : M.active a = T.sup M.variations := by
    simp only [Model.active,Finset.sup_eq_iSup,T,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [he]
  exact pred T fun _ h => (Finset.mem_filter.mp h).2

theorem local_predict (hx : P.Controlled x) (hz : ∀ i t, M.F (x i t) = 0)
    {j : Sensor} {v : Stage → Vec (M.m j)} (hv : Tendsto v along (𝓝 0))
    (hm : ∀ i, v i ∈ M.visible a j) :
    (P.localLabel j (fun i t => M.reading j (x i t) + v i)).h (P.words x Finset.univ) = 0 := by
  obtain ⟨g,hg,h⟩ := lift_on (M.reading j) (M.active a)
  have he := P.predicts_active hx hz _ (tendsto_map_zero hv g) (fun i => hg _)
  rw [P.shift_words] at he
  have ht := Label.bundle_le (P.word (fun i t => x i t + g (v i))) (Finset.mem_univ j)
  have hl : P.word (fun i t => x i t + g (v i)) j =
      P.localLabel j (fun i t => M.reading j (x i t) + v i) := by
    unfold word
    simp only [map_add,h _ (hm _)]
  rw [hl] at ht
  exact le_antisymm ((Label.h_anti _ ht).trans_eq he) (Label.nonneg _ _)

end ThreeSensors.Asymp.Setting
