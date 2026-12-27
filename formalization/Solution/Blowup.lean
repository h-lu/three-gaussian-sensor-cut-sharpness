module

public import Solution.TightSpace

/-! The rational block-matrix Hall theorem. Split at a tight subspace, then
combine the two matrices with a single generic rational parameter. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
namespace ThreeSensors.Blowup
variable {E F G : Type} [AddCommGroup E] [Module ℚ E]
  [AddCommGroup F] [Module ℚ F] [AddCommGroup G] [Module ℚ G]
  (L : G →ₗ[ℚ] E →ₗ[ℚ] F) (V : Submodule ℚ E) {k : ℕ}

def restrictFamily : G →ₗ[ℚ] V →ₗ[ℚ] F where
  toFun g := (L g).domRestrict V
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def quotientFamily : G →ₗ[ℚ] (E ⧸ V) →ₗ[ℚ] (F ⧸ images L V) where
  toFun g := V.mapQ (images L V) (L g) (fun _ hv => image_mem L g hv)
  map_add' g h := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := V.mkQ_surjective v
    change (images L V).mkQ (L (g + h) x) =
      (images L V).mkQ (L g x) + (images L V).mkQ (L h x)
    simp
  map_smul' c g := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,rfl⟩ := V.mkQ_surjective v
    change (images L V).mkQ (L (c • g) x) = c • (images L V).mkQ (L g x)
    simp

theorem hall_restrict [FiniteDimensional ℚ F] (h : Hall L) : Hall (restrictFamily L V) := by
  intro U
  have hi : images L (U.map V.subtype) ≤ images (restrictFamily L V) U := by
    apply iSup_le
    rintro g _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact image_mem (restrictFamily L V) g hv
  rw [← Submodule.finrank_map_subtype_eq V U]
  exact (h _).trans (Submodule.finrank_mono hi)

theorem hall_quotient [FiniteDimensional ℚ E] [FiniteDimensional ℚ F] (h : Hall L)
    (hV : finrank ℚ V = finrank ℚ (images L V)) : Hall (quotientFamily L V) := by
  intro U
  let T := U.comap V.mkQ
  let W := images L V
  have hi : (images L T).map W.mkQ ≤ images (quotientFamily L V) U := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply iSup_le
    rintro g _ ⟨v,hv,rfl⟩
    exact image_mem (quotientFamily L V) g (show V.mkQ v ∈ U from hv)
  have hT : V ≤ T := by
    intro x hx
    change V.mkQ x ∈ U
    rw [Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact U.zero_mem
  have hleft := rank_on V.mkQ T
  have ht : T.map V.mkQ = U := Submodule.map_comap_eq_of_surjective V.mkQ_surjective _
  rw [ht,V.ker_mkQ,inf_eq_right.mpr hT] at hleft
  have hright := rank_on W.mkQ (images L T)
  rw [W.ker_mkQ] at hright
  have hl := h T
  have hm := Submodule.finrank_mono hi
  have hd : finrank ℚ (images L T ⊓ W : Submodule ℚ F) ≤ finrank ℚ V :=
    (Submodule.finrank_mono inf_le_right).trans hV.ge
  exact Nat.le_of_add_le_add_right ((hleft.le.trans hl).trans
    (hright.ge.trans (Nat.add_le_add hm hd)))

theorem combine [FiniteDimensional ℚ E] {a b : Fin k → Fin k → G}
    (ha : Function.Injective (array (restrictFamily L V) a))
    (hb : Function.Injective (array (quotientFamily L V) b)) :
    ∃ d : Fin k → Fin k → G, Function.Injective (array L d) := by
  let P := array (k := k) (restrictFamily L V)
  let Q := array (k := k) (quotientFamily L V)
  obtain ⟨c,hp,hq⟩ := ((generic_injective (P a) (P b) ha).and
    (generic_injective_right (Q a) (Q b) hb)).exists
  let d := c • a + b
  have hr : Function.Injective (P d) := by unfold d; rw [map_add,map_smul]; exact hp
  have ht : Function.Injective (Q d) := by unfold d; rw [map_add,map_smul]; exact hq
  refine ⟨d,LinearMap.ker_eq_bot.mp (bot_unique ?_)⟩
  intro x hx
  have he := LinearMap.mem_ker.mp hx
  have hq0 : (fun j => V.mkQ (x j)) = 0 := by
    apply ht
    rw [map_zero]
    ext i
    have hh := congrArg (images L V).mkQ (congrFun he i)
    rw [array_apply,map_sum,Pi.zero_apply,map_zero] at hh
    unfold Q
    rw [array_apply]
    exact hh
  let y : Fin k → V := fun i => ⟨x i,(Submodule.Quotient.mk_eq_zero _).mp (congrFun hq0 i)⟩
  have hy : y = 0 := by
    apply hr
    rw [map_zero]
    ext i
    have hh := congrFun he i
    rw [array_apply] at hh
    unfold P
    rw [array_apply]
    exact hh
  change x = 0
  exact funext fun i => congrArg Subtype.val (congrFun hy i)

theorem exists_injective [FiniteDimensional ℚ E] [FiniteDimensional ℚ F] (h : Hall L)
    (hk : finrank ℚ E * finrank ℚ E < k) :
    ∃ a : Fin k → Fin k → G, Function.Injective (array L a) := by
  induction hnE : finrank ℚ E using Nat.strong_induction_on generalizing E F with
  | ind n ih =>
    by_contra hn
    obtain ⟨V,hp,hl,he⟩ := tight_space L h hk hn
    have hq : finrank ℚ (E ⧸ V) < finrank ℚ E := by
      have := V.finrank_quotient_add_finrank
      omega
    obtain ⟨a,ha⟩ := ih _ (hl.trans_eq hnE) (restrictFamily L V) (hall_restrict L V h)
      (lt_of_le_of_lt (Nat.mul_le_mul hl.le hl.le) hk) rfl
    obtain ⟨b,hb⟩ := ih _ (hq.trans_eq hnE) (quotientFamily L V) (hall_quotient L V h he)
      (lt_of_le_of_lt (Nat.mul_le_mul hq.le hq.le) hk) rfl
    exact hn (combine L V ha hb)

end ThreeSensors.Blowup
