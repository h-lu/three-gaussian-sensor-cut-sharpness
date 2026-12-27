module

public import Solution.LabelEntropy
public import Solution.EntropyGain

/-! Conditioning on the second sample. A normalized entropy on the
product lies between two choices of deterministic slices. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
namespace ThreeSensors.FD
variable {I J : Type} [Fintype I] [Fintype J]

abbrev slice (P : Setoid (I × J)) (j : J) := Setoid.comap (fun a => (a,j)) P

theorem size_slice (P : Setoid (I × J)) (i : I) (j : J) :
    size (P ⊓ ((⊤ : Setoid I).prod ⊥)) (i,j) = size (slice P j) i := by
  unfold size
  congr 1
  refine Finset.card_bij' (fun p _ => p.1) (fun k _ => (k,j)) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a,b⟩ h
    have he := (mem_cell _).mp h
    have hb : j = b := he.2.2
    subst b
    exact (mem_cell _).mpr he.1
  · exact fun k hk => (mem_cell _).mpr ⟨(mem_cell (slice P j)).mp hk,trivial,rfl⟩
  · exact fun p hp => Prod.ext rfl ((mem_cell _).mp hp).2.2

theorem h_slice (P K : Setoid (I × J)) :
    h P (K ⊓ ((⊤ : Setoid I).prod ⊥)) = avg (fun j => h (slice P j) (slice K j)) := by
  simp only [h_eq]
  rw [avg_prod,avg_comm (fun i j => info P (K ⊓ (⊤ : Setoid I).prod ⊥) (i,j))]
  apply avg_congr
  intro j
  apply avg_congr
  intro i
  rw [info,← inf_assoc,size_slice,size_slice]
  rfl

end ThreeSensors.FD

namespace ThreeSensors.Asymp.Label
open FD
variable {s : World} {U V : Sample s}

def left (P : Label U) (V : Sample s) := P.prod (⊤ : Label V)
def right (U : Sample s) (P : Label V) := (⊤ : Label U).prod P

theorem prod_inf (P L : Label U) (Q K : Label V) :
    P.prod Q ⊓ L.prod K = (P ⊓ L).prod (Q ⊓ K) := by
  apply ext
  exact fun _ _ _ _ => and_and_and_comm

theorem left_right (P : Label U) (Q : Label V) : P.left V ⊓ right U Q = P.prod Q := by
  rw [left,right,prod_inf,inf_top_eq,top_inf_eq]

theorem H_left (P : Label U) (V : Sample s) : (P.left V).H = P.H := by
  rw [left,H_prod,H_top,add_zero]

theorem H_right (U : Sample s) (P : Label V) : (right U P).H = P.H := by
  rw [right,H_prod,H_top,zero_add]

variable (P K : Label (U.prod V))

def slice (j : ∀ i, V.I i) : Label U :=
  P.pull fun i t => (t,j i)

def atSlice (i : Stage) (j : V.I i) : ℝ :=
  (∫ ω, FD.h (FD.slice (P.rel i ω) j) (FD.slice (K.rel i ω) j) ∂s.μ) / s.unit i

theorem atSlice_limit (j : ∀ i, V.I i) :
    Tendsto (fun i => P.atSlice K i (j i)) along (nhds ((P.slice j).h (K.slice j))) :=
  ((P.slice j).val (K.slice j)).tendsto

theorem avg_slice_limit : Tendsto (fun i => avg (P.atSlice K i)) along
    (nhds (P.h (K ⊓ right U ⊥))) := by
  apply (P.val (K ⊓ right U ⊥)).tendsto.congr'
  filter_upwards with i
  let f (j : V.I i) (ω : s.Ω) := FD.h (FD.slice (P.rel i ω) j) (FD.slice (K.rel i ω) j)
  have hi (j : V.I i) : Integrable (f j) s.μ := by
    let p : ∀ k, (U.I k) → (U.prod V).I k := fun k t =>
      (t,if h : i = k then h ▸ j else Classical.ofNonempty)
    have he := ((P.pull p).val (K.pull p)).finite i
    have hf : f j = fun ω => FD.h ((P.pull p).rel i ω) ((K.pull p).rel i ω) := by
      simp only [pull,p]
      rfl
    rw [hf]
    exact he
  have he (ω : s.Ω) : FD.h (P.rel i ω) ((K ⊓ right U ⊥).rel i ω) =
      avg (fun j => f j ω) := FD.h_slice (P.rel i ω) (K.rel i ω)
  simp only [World.expect,he]
  rw [(avg_integral hi).2]
  simp only [avg,atSlice,← Finset.sum_div,f]
  ring

theorem slice_bounds : ∃ j k : ∀ i, V.I i,
    (P.slice j).h (K.slice j) ≤ P.h (K ⊓ right U ⊥) ∧
    P.h (K ⊓ right U ⊥) ≤ (P.slice k).h (K.slice k) := by
  choose j hj using fun i => Finite.exists_min (P.atSlice K i)
  choose k hk using fun i => Finite.exists_max (P.atSlice K i)
  refine ⟨j,k,le_of_tendsto_of_tendsto (P.atSlice_limit K j) (P.avg_slice_limit K) ?_,
    le_of_tendsto_of_tendsto (P.avg_slice_limit K) (P.atSlice_limit K k) ?_⟩
  · exact .of_forall fun i => (avg_const (I := V.I i) _).symm.trans_le (avg_mono (hj i))
  · exact .of_forall fun i => avg_le (hk i)

theorem h_slice {r : ℝ} (h : ∀ j : ∀ i, V.I i, (P.slice j).h (K.slice j) = r) :
    P.h (K ⊓ right U ⊥) = r := by
  obtain ⟨j,k,hj,hk⟩ := P.slice_bounds K
  exact le_antisymm (hk.trans_eq (h _)) ((h j).symm.trans_le hj)

theorem h_tensor (L : Label U) (A : Label V) :
    P.h (L.prod A) ≤ P.h ((⊥ : Label U).prod A) + P.h (L.prod ⊥) :=
  (P.val (L.prod A)).le ((P.val ((⊥ : Label U).prod A)).add (P.val (L.prod ⊥)))
    (fun _ _ => FD.h_tensor _ _ _)

end ThreeSensors.Asymp.Label
