module

public import Solution.ShiftEntropy

/-! On perturbations in the kernel, the outside of a tight cut predicts
all the words. This also holds for cuts of target rank zero. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors.Asymp.Setting
variable {M : Model} {a : Triple} (P : Setting M a) {U V : Sample P.W}
  {x : ∀ i, U.I i → M.X} {y : ∀ i, V.I i → M.X}

theorem outside_shift (S : Finset Sensor) {w : Stage → M.X} (hw : ∀ i, w i ∈ M.variations S) :
    P.shift w (P.words x Sᶜ) = P.words x Sᶜ := by
  rw [P.shift_words]
  apply Label.ext
  intro i ω t u
  have he (r : U.I i) (j : Sensor) (hj : j ∈ Sᶜ) :
      M.messages (P.c i) (M.move (x i r + w i) ω) j =
        M.messages (P.c i) (M.move (x i r) ω) j :=
    Model.same_local j (by
      rw [map_add,add_eq_left]
      exact (M.mem_variations_iff _ _).mp (hw i) j (Finset.mem_compl.mp hj))
  refine (P.words_rel (fun i t => x i t + w i) Sᶜ i ω t u).trans
    (Iff.trans ?_ (P.words_rel x Sᶜ i ω t u).symm)
  exact forall_congr' fun j => forall_congr' fun hj => by rw [he t _ hj,he u _ hj]

theorem outside_sum (x : ∀ i, U.I i → M.X) (S : Finset Sensor)
    (hy : ∀ i t, y i t ∈ M.variations S) :
    P.words (U := U.prod V) (fun i t => x i t.1 + y i t.2) Sᶜ =
      (P.words x Sᶜ).left V := by
  apply Label.ext
  intro i ω t u
  have he (r : U.I i × V.I i) (j : Sensor) (hj : j ∈ Sᶜ) :
      M.messages (P.c i) (M.move (x i r.1 + y i r.2) ω) j =
        M.messages (P.c i) (M.move (x i r.1) ω) j :=
    Model.same_local j (by
      rw [map_add,add_eq_left]
      exact (M.mem_variations_iff _ _).mp (hy i r.2) j (Finset.mem_compl.mp hj))
  refine (P.words_rel (U := U.prod V) (fun i r => x i r.1 + y i r.2) Sᶜ i ω t u).trans
    (Iff.trans ?_ ((P.words_rel x Sᶜ i ω t.1 u.1).symm.trans
      ⟨fun h => ⟨h,trivial⟩,And.left⟩))
  exact forall_congr' fun j => forall_congr' fun hj => by rw [he t _ hj,he u _ hj]

theorem sum_h (x : ∀ i, U.I i → M.X) (hy : Tiny y) (S T : Finset Sensor) :
    (P.words (U := U.prod V) (fun i t => x i t.1 + y i t.2) S).h
      (P.words (U := U.prod V) (fun i t => x i t.1 + y i t.2) T ⊓ Label.right U ⊥) =
        (P.words x S).h (P.words x T) := by
  apply Label.h_slice
  intro j
  rw [P.words_sum_slice,P.words_sum_slice]
  exact P.shift_h (hy.choose j) _ _

theorem tight_predict (hx : P.Controlled x) (hz : ∀ i t, M.F (x i t) = 0)
    {S : Finset Sensor} (hs : M.tight a S) :
    (P.words x S).h (P.words x Sᶜ) = 0 := by
  let Y := Series.grid P.W (M.variations S)
  let z : ∀ i, (U.prod Y.sample).I i → M.X := fun i t => x i t.1 + Y.X i t.2
  have hc : P.Controlled z := (hx.pull (fun _ => Prod.fst)).add
    (Y.ctrl.pull (fun _ => Prod.snd))
  let T : Label Y.sample := Y.obs M.F
  have he : T.H = M.cutRank S := Series.grid_map_ent P.W (M.variations S) M.F
  have hk : Label.ker (fun i t => M.F (z i t)) = Label.right U T := by
    apply Label.ext
    intro i ω t u
    change M.F (x i t.1 + Y.X i t.2) = M.F (x i u.1 + Y.X i u.2) ↔
      True ∧ M.F (Y.X i t.2) = M.F (Y.X i u.2)
    rw [map_add,map_add,hz,hz,zero_add,zero_add,true_and]
  have hd := P.decode hc
  rw [hk,P.words_compl _ S] at hd
  have ho : P.words z Sᶜ = (P.words x Sᶜ).left Y.sample :=
    P.outside_sum x S (y := Y.X) (fun i t => ((Series.full P.W (M.variations S)).X i t).property)
  have ht : (Label.right U T).h (P.words z Sᶜ) = ∑ j ∈ S, a j := by
    rw [ho,Label.right,Label.left,Label.h_prod,Label.top_h,zero_add,Label.h_top,he,hs]
  have hi := Label.compare (P.words z S) (Label.right U T) (P.words z Sᶜ)
  rw [ht,hd] at hi
  have hm : P.words z Sᶜ ⊓ Label.right U ⊥ ≤ Label.right U T ⊓ P.words z Sᶜ :=
    le_inf (inf_le_right.trans (fun _ _ _ _ h => ⟨trivial,show T.rel _ _ _ _ from
      (show _ = _ from h.2) ▸ Setoid.refl' _ _⟩)) inf_le_left
  refine le_antisymm ?_ (Label.nonneg _ _)
  rw [← P.sum_h x Y.ctrl.small]
  refine (Label.h_mono _ hm).trans ?_
  linarith only [hi,P.words_bound hc.small S (P.words z Sᶜ)]

end ThreeSensors.Asymp.Setting
