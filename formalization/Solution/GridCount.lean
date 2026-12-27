module

public import Solution.Controlled

/-! Exact image bounds, including the bound on the number of distinct
values within one small ball used in list decoding. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter Real
namespace ThreeSensors.Asymp.Scale
variable {s : Scale} {d : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E]
    {I : Stage → Type} {X : ∀ i, I i → E}

theorem linear_eval (s : Scale) (f : Coords d →ₗ[ℝ] ℝ) :
    ∀ᶠ i in along, ∀ x : s.Cube d i, f (s.point d i x) ∈ s.B i := by
  let b := Pi.basisFun ℝ (Fin d)
  filter_upwards [s.linear_form (fun j => f (b j))] with i hi x
  have he := congrArg f (b.sum_repr (s.point d i x))
  rw [← he]
  simpa only [map_sum,map_smul,smul_eq_mul,b,Pi.basisFun_repr,point,mul_comm (f _)] using hi x

theorem Controlled.image {e : ℕ} (hx : s.Controlled X) (f : E →ₗ[ℝ] Coords e) :
    ∀ᶠ i in along, ∀ a j, f (X i a) j ∈ s.B i := by
  obtain ⟨d,g,hg⟩ := hx
  have ht := eventually_all.mpr (fun j : Fin e =>
    s.linear_eval ((LinearMap.proj j).comp (f.comp g)))
  filter_upwards [ht] with i hi a j
  obtain ⟨x,hx⟩ := hg i a
  rw [← hx]
  exact hi j x

theorem Controlled.count_coords {e : ℕ} (hx : s.Controlled X) (f : E →ₗ[ℝ] Coords e) :
    ∀ᶠ i in along, ∀ T : Finset (I i), Set.InjOn (fun a => f (X i a)) T →
      (T.card:ℝ) ≤ exp (e * s.unit i) := by
  classical
  filter_upwards [hx.image f] with i hi T ht
  have he := Finset.card_le_card_of_injOn (s := T)
    (t := Fintype.piFinset (fun _ : Fin e => s.B i)) (fun a => f (X i a))
    (fun a _ => Fintype.mem_piFinset.mpr (hi a)) ht
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_pow,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (s.cap i) e

theorem Controlled.count_in (hx : s.Controlled X) (P : Submodule ℝ E) [FiniteDimensional ℝ P] :
    ∀ᶠ i in along, ∀ T : Finset (I i), Set.InjOn (X i) T →
      (∀ a ∈ T, ∀ b ∈ T, X i a - X i b ∈ P) →
      (T.card:ℝ) ≤ exp (finrank ℝ P * s.unit i) := by
  let e := (coordEquiv P).symm
  obtain ⟨g,hg⟩ := e.toLinearMap.exists_extend
  filter_upwards [hx.count_coords g] with i hi T ht hp
  apply hi
  intro a ha b hb he
  let x : P := ⟨_,hp a ha b hb⟩
  have hz : e x = 0 := by
    rw [← map_zero e] -- the zero in coordinates
    have hv : g (X i a - X i b) = e x := DFunLike.congr_fun hg x
    rw [← hv,map_sub,show g (X i a) = g (X i b) from he,sub_self,map_zero]
  exact ht ha hb (sub_eq_zero.mp (congrArg Subtype.val (e.map_eq_zero_iff.mp hz)))

theorem Controlled.count [FiniteDimensional ℝ E] (hx : s.Controlled X) :
    ∀ᶠ i in along, ∀ T : Finset (I i), Set.InjOn (X i) T →
      (T.card:ℝ) ≤ exp (finrank ℝ E * s.unit i) := by
  filter_upwards [hx.count_coords (coordEquiv E).symm.toLinearMap] with i hi T ht
  exact hi T fun _ ha _ hb h => ht ha hb ((coordEquiv E).symm.injective h)

def spacePoint (s : Scale) (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (i : Stage) (x : s.Cube (finrank ℝ E) i) : E := coordEquiv E (s.point _ i x)

theorem controlled_space (s : Scale) (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :
    s.Controlled (s.spacePoint E) := (s.controlled_point _).map (coordEquiv E).toLinearMap

def slack (s : Scale) (d : ℕ) (i : Stage) :=
  d * s.unit i - log (Fintype.card (s.Cube d i))

theorem slack_nonneg (s : Scale) (d : ℕ) (i : Stage) : 0 ≤ s.slack d i :=
  sub_nonneg.mpr (s.cube_le d i)

theorem slack_limit (s : Scale) (d : ℕ) :
    Tendsto (fun i => s.slack d i / s.unit i) along (nhds 0) := by
  have he := (tendsto_const_nhds (x := (d:ℝ))).sub (s.cube_tendsto d)
  simp only [slack,sub_div,mul_div_cancel_right₀ _ (s.unit_pos _).ne']
  simpa only [sub_self] using! he

end ThreeSensors.Asymp.Scale
