module

public import Solution.Stages
public import Solution.LinearBounds

/-! A draw is controlled when its values lie in a fixed linear image of
a finite product of the scalar grid. This is preserved by taking joint
values, independent products and linear maps. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter Real
open scoped Topology
namespace ThreeSensors.Asymp.Scale

variable {s : Scale} {d e : ℕ} {E F : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {I J : Stage → Type}

abbrev Cube (s : Scale) (d : ℕ) (i : Stage) := Fin d → s.A i

def point (s : Scale) (d : ℕ) (i : Stage) (x : s.Cube d i) : Coords d := fun j => (x j).val

theorem point_injective (s : Scale) (d : ℕ) (i : Stage) : Function.Injective (s.point d i) :=
  fun _ _ h => funext fun j => Subtype.ext (congrFun h j)

theorem log_card_cube (s : Scale) (d : ℕ) (i : Stage) :
    log (Fintype.card (s.Cube d i)) = d * log (s.A i).card := by
  unfold Cube
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Nat.cast_pow,log_pow]

theorem cube_le (s : Scale) (d : ℕ) (i : Stage) :
    log (Fintype.card (s.Cube d i)) ≤ d * s.unit i := by
  rw [s.log_card_cube]
  exact mul_le_mul_of_nonneg_left (s.log_le i) (Nat.cast_nonneg _)

theorem cube_tendsto (s : Scale) (d : ℕ) :
    Tendsto (fun i => log (Fintype.card (s.Cube d i)) / s.unit i) along (𝓝 (d:ℝ)) := by
  simpa only [log_card_cube,mul_div_assoc,mul_one] using! s.log_tendsto.const_mul (d:ℝ)

theorem point_norm (s : Scale) (d : ℕ) (i : Stage) (x : s.Cube d i) :
    ‖s.point d i x‖ ≤ 1 / width i := by
  have := width_pos i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  exact fun j => (Real.norm_eq_abs _).trans_le ((s.good i).small _ (x j).property)

theorem point_spacing (s : Scale) (d : ℕ) (i : Stage) {x y : s.Cube d i} (hne : x ≠ y) :
    width i / (2:ℝ) ^ s.b i < ‖s.point d i x - s.point d i y‖ := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  have he := (s.good i).sep _ (x j).property _ (y j).property (Subtype.val_injective.ne hj)
  apply he.trans_le
  simpa only [Pi.sub_apply,point,Real.norm_eq_abs] using
    norm_le_pi_norm (s.point d i x - s.point d i y) j

def Controlled (s : Scale) (X : ∀ i, I i → E) : Prop :=
  ∃ (d : ℕ) (f : Coords d →ₗ[ℝ] E), ∀ i a, ∃ x, f (s.point d i x) = X i a

theorem controlled_point (s : Scale) (d : ℕ) : s.Controlled (s.point d) :=
  ⟨d,LinearMap.id,fun _ a => ⟨a,rfl⟩⟩

theorem controlled_zero (s : Scale) (I : Stage → Type) :
    s.Controlled (I := I) (fun _ _ => (0:E)) :=
  ⟨0,0,fun _ _ => ⟨Fin.elim0,rfl⟩⟩

namespace Controlled
variable {X : ∀ i, I i → E} {Y : ∀ i, J i → F}

theorem map (hx : s.Controlled X) (L : E →ₗ[ℝ] F) :
    s.Controlled (fun i a => L (X i a)) := by
  obtain ⟨d,f,hf⟩ := hx
  refine ⟨d,L.comp f,fun i a => ?_⟩
  obtain ⟨x,h⟩ := hf i a
  exact ⟨x,congrArg L h⟩

theorem pull (hx : s.Controlled X) (p : ∀ i, J i → I i) :
    s.Controlled (fun i a => X i (p i a)) := by
  obtain ⟨d,f,hf⟩ := hx
  exact ⟨d,f,fun i a => hf i (p i a)⟩

theorem pair {Y : ∀ i, I i → F} (hx : s.Controlled X) (hy : s.Controlled Y) :
    s.Controlled (fun i a => (X i a,Y i a)) := by
  obtain ⟨d,f,hf⟩ := hx
  obtain ⟨e,g,hg⟩ := hy
  let p : Coords (d+e) →ₗ[ℝ] Coords d := LinearMap.pi fun j => LinearMap.proj (j.castAdd e)
  let q : Coords (d+e) →ₗ[ℝ] Coords e := LinearMap.pi fun j => LinearMap.proj (j.natAdd d)
  refine ⟨d+e,(f.comp p).prod (g.comp q),fun i a => ?_⟩
  obtain ⟨x,hx⟩ := hf i a
  obtain ⟨y,hy⟩ := hg i a
  have hp : p (s.point _ i (Fin.append x y)) = s.point _ i x := by
    funext j
    change (Fin.append x y (j.castAdd e)).val = (x j).val
    rw [Fin.append_left]
  have hq : q (s.point _ i (Fin.append x y)) = s.point _ i y := by
    funext j
    change (Fin.append x y (j.natAdd d)).val = (y j).val
    rw [Fin.append_right]
  exact ⟨Fin.append x y,Prod.ext ((congrArg f hp).trans hx) ((congrArg g hq).trans hy)⟩

theorem prod (hx : s.Controlled X) (hy : s.Controlled Y) :
    s.Controlled (fun i (p : I i × J i) => (X i p.1,Y i p.2)) :=
  (hx.pull (fun _ => Prod.fst)).pair (hy.pull (fun _ => Prod.snd))

theorem add {Y : ∀ i, I i → E} (hx : s.Controlled X) (hy : s.Controlled Y) :
    s.Controlled (fun i a => X i a + Y i a) :=
  (hx.pair hy).map ((LinearMap.fst ℝ E E) + LinearMap.snd ℝ E E)

theorem sub {Y : ∀ i, I i → E} (hx : s.Controlled X) (hy : s.Controlled Y) :
    s.Controlled (fun i a => X i a - Y i a) :=
  (hx.pair hy).map ((LinearMap.fst ℝ E E) - LinearMap.snd ℝ E E)

theorem tiny {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Z : ∀ i, I i → G} (hz : s.Controlled Z) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in along, ∀ a, ‖Z i a‖ ≤ δ := by
  obtain ⟨d,f,hf⟩ := hz
  obtain ⟨K,hK,h⟩ := upper_linear f
  have ht := (shrink.const_mul K)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const hδ] with i hi a
  obtain ⟨x,hx⟩ := hf i a
  rw [← hx]
  exact (h _).trans ((mul_le_mul_of_nonneg_left (s.point_norm d i x) hK.le).trans hi)

end Controlled
end ThreeSensors.Asymp.Scale
