module

public import Solution.Containment

/-! Products of independent uncertainties and correlated observations
of one uncertainty. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Asymp.Series

variable {s : World} {E F G H : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G] [AddCommGroup H] [Module ℝ H]

theorem observe_le (X : Series s E) {f : E →ₗ[ℝ] F} {g : E →ₗ[ℝ] G}
    (he : ∀ x, f x = 0 → g x = 0) : (X.map g).ent ≤ (X.map f).ent := by
  apply Label.h_anti X.lab
  intro i ω a b e
  change g (X.X i a) = g (X.X i b)
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    apply he
    rw [map_sub,sub_eq_zero]
    exact e)

theorem observe_eq (X : Series s E) {f : E →ₗ[ℝ] F} {g : E →ₗ[ℝ] G}
    (he : ∀ x, f x = 0 ↔ g x = 0) : (X.map f).ent = (X.map g).ent :=
  le_antisymm (X.observe_le fun x => (he x).mpr) (X.observe_le fun x => (he x).mp)

theorem observe_pair (X : Series s E) {f : E →ₗ[ℝ] F} {g : E →ₗ[ℝ] G} {u : E →ₗ[ℝ] H}
    (he : ∀ x, f x = 0 → g x = 0 → u x = 0) :
    (X.map u).ent ≤ (X.map f).ent + (X.map g).ent :=
  (X.observe_le (f := f.prod g) (fun x e => he x (congrArg Prod.fst e)
    (congrArg Prod.snd e))).trans (X.pair_le f g)

theorem ent_given_map (X : Series s E) (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G) :
    ((X.given f).map g).ent = (X.map (f.prod g)).ent - (X.map f).ent := by
  have e : (X.map (f.prod g)).value = (X.map f).value ⊓ (X.map g).value :=
    Label.ext fun _ _ _ _ => (Prod.mk.injEq ..).to_iff
  change _ = (X.map (f.prod g)).value.h X.lab - (X.map f).value.h X.lab
  erw [e,Label.chain,add_sub_cancel_left]
  rfl

section
variable (X : Series s E) (Y : Series s F)

theorem map_prod (f : E →ₗ[ℝ] G) (g : F →ₗ[ℝ] H) :
    (X.prod Y).map (f.prodMap g) = (X.map f).prod (Y.map g) := rfl

theorem prod_fst_ent :
    ((X.prod Y).map (LinearMap.fst ℝ E F)).ent = X.ent :=
  ((X.prod Y).map _).val.eq X.val
    (fun i ω => FD.h_fst (X.X i) (X.lab.rel i ω) (Y.lab.rel i ω))

theorem prod_snd_ent :
    ((X.prod Y).map (LinearMap.snd ℝ E F)).ent = Y.ent :=
  ((X.prod Y).map _).val.eq Y.val
    (fun i ω => FD.h_snd (Y.X i) (X.lab.rel i ω) (Y.lab.rel i ω))

theorem fst_plus_ent (Z : Series s E) :
    (((X.prod Y).map (LinearMap.fst ℝ E F)).plus Z).ent = (X.plus Z).ent :=
  (((X.prod Y).map _).plus Z).val.eq (X.plus Z).val
    (fun i ω => (X.draw i ω).plus_prod_fst (Y.draw i ω) (Z.draw i ω) (fun x => x))

theorem snd_plus_ent (Z : Series s F) :
    (((X.prod Y).map (LinearMap.snd ℝ E F)).plus Z).ent = (Y.plus Z).ent :=
  (((X.prod Y).map _).plus Z).val.eq (Y.plus Z).val
    (fun i ω => (X.draw i ω).plus_prod_snd (Y.draw i ω) (Z.draw i ω) (fun x => x))

end

theorem fst_snd_le (T : Series s (E × F)) :
    T.ent ≤ (T.map (LinearMap.fst ℝ E F)).ent + (T.map (LinearMap.snd ℝ E F)).ent :=
  T.pair_le (LinearMap.fst ℝ E F) (LinearMap.snd ℝ E F)

variable {X : Series s E} {Y : Series s F} {T : Series s (E × F)}

theorem fst_below {Z : Series s E} (h : X.Below Z) (Y : Series s F) :
    ((X.prod Y).map (LinearMap.fst ℝ E F)).Below Z :=
  (fst_plus_ent X Y Z).trans h.eq

theorem snd_below {Z : Series s F} (h : Y.Below Z) (X : Series s E) :
    ((X.prod Y).map (LinearMap.snd ℝ E F)).Below Z :=
  (snd_plus_ent X Y Z).trans h.eq

theorem joint_below (hx : (T.map (LinearMap.fst ℝ E F)).Below X)
    (hy : (T.map (LinearMap.snd ℝ E F)).Below Y) : T.Below (X.prod Y) := by
  apply below_of_le
  rw [plus_comm,ent_prod]
  have he := fst_snd_le ((X.prod Y).plus T)
  rwa [map_plus,map_plus,fst_plus_ent,snd_plus_ent,hx.eq',hy.eq'] at he

theorem Below.prod {X' : Series s E} {Y' : Series s F}
    (hx : X.Below X') (hy : Y.Below Y') : (X.prod Y).Below (X'.prod Y') :=
  joint_below (fst_below hx _) (snd_below hy _)

theorem Stable.prod (hx : X.Stable) (hy : Y.Stable) : (X.prod Y).Stable :=
  hx.below.prod hy.below

theorem Below.dependent {W : Series s G} {Z : Series s E} {f g : G →ₗ[ℝ] E}
    (hx : (W.map f).Below X) (hz : (W.map g).Below Z) :
    (W.map (f+g)).Below (X.plus Z) :=
  (joint_below (T := W.map (f.prod g)) hx hz).map
    (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E)

theorem Below.residual {W : Series s G} {f g : G →ₗ[ℝ] E} (hx : (W.map f).Below X)
    (he : (W.map (g-f)).ent = 0) : (W.map g).Below X := by
  have ht := (W.prod X).observe_pair
    (u := g.coprod (LinearMap.id : Module.End ℝ E))
    (f := f.coprod (LinearMap.id : Module.End ℝ E))
    (g := (g-f).comp (LinearMap.fst ℝ G E)) (by
      rintro ⟨w,x⟩ h h'
      change f w + x = 0 at h
      change g w - f w = 0 at h'
      change g w + x = 0
      rw [sub_eq_zero.mp h',h])
  change ((W.map g).plus X).ent ≤ ((W.map f).plus X).ent +
    (((W.map (g-f)).prod X).map (LinearMap.fst ℝ E E)).ent at ht
  rw [prod_fst_ent,he,add_zero,hx.eq] at ht
  exact below_of_le ht

end ThreeSensors.Asymp.Series
