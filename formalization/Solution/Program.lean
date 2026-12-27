module

public import Solution.Pencil
public import Mathlib.Analysis.Convex.Basic

/-! The common witness of Definition 2.3. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors

def incident (z : Block → ℝ) (i : Sensor) : ℝ :=
  ∑ S : Block, if i ∈ S.val then z S else 0

def singles (u : Triple) (S : Block) : ℝ :=
  ∑ i, if Block.single i = S then u i else 0

@[simp] theorem singles_single (u : Triple) (i : Sensor) :
    singles u (Block.single i) = u i := by
  simp [singles,Block.single_injective.eq_iff]

theorem singles_nonsingle (u : Triple) {S : Block} (h : 1 < S.val.card) :
    singles u S = 0 := by
  have he (i : Sensor) : Block.single i ≠ S := by
    rintro rfl
    simp at h
  simp [singles,he]

theorem singles_nonneg {u : Triple} (h : 0 ≤ u) : 0 ≤ singles u :=
  fun _ => Finset.sum_nonneg fun i _ => ite_nonneg (h i) le_rfl

theorem eq_singles {z : Block → ℝ} (h : ∀ S : Block, 1 < S.val.card → z S = 0) :
    z = singles (fun i => z (Block.single i)) := by
  funext S
  rcases Block.cases S with ⟨i,rfl⟩ | hn
  · rw [singles_single]
  · rw [h S hn,singles_nonsingle _ hn]

@[simp] theorem incident_singles (u : Triple) (i : Sensor) : incident (singles u) i = u i := by
  unfold incident
  rw [Finset.sum_eq_single (Block.single i)]
  · simp
  · intro S _ hn
    rcases Block.cases S with ⟨j,rfl⟩ | h
    · simp [Block.single_injective.ne_iff.mp hn |>.symm]
    · simp [singles_nonsingle _ h]
  · simp

@[simp] theorem sum_singles (u : Triple) : ∑ S, singles u S = ∑ i, u i := by
  unfold singles
  rw [Finset.sum_comm]
  simp

theorem incident_linear (z w : Block → ℝ) (r t : ℝ) (i : Sensor) :
    incident (r • z + t • w) i = r * incident z i + t * incident w i := by
  simp [incident,Finset.mul_sum,← Finset.sum_add_distrib,ite_add_ite,mul_ite]

namespace Model

variable {M : Model} {a a' : Triple} {z w : Block → ℝ} {s t : ℝ}

structure Admissible (M : Model) (z : Block → ℝ) (s : ℝ) : Prop where
  ordinary : 0 ≤ z
  star : 0 ≤ s
  rank : ∀ (J : Finset Block) (E : Plane),
    (finrank ℚ E : ℝ) * s + ∑ S ∈ J, z S ≤ (M.quotientRank J E : ℝ)

def Demand (M : Model) (a : Triple) (z : Block → ℝ) (s : ℝ) : Prop :=
  ∀ i, (finrank ℝ (M.U i) : ℝ) - a i ≤ s + incident z i

theorem mem_program_iff : a ∈ M.program ↔ 0 ≤ a ∧
    ∃ z s, M.Admissible z s ∧ M.Demand a z s := by
  exact ⟨fun ⟨ha,z,s,hz,hs,hD,hR⟩ => ⟨ha,z,s,⟨hz,hs,hR⟩,hD⟩,
    fun ⟨ha,z,s,h,hD⟩ => ⟨ha,z,s,h.ordinary,h.star,hD,h.rank⟩⟩

theorem Admissible.zero (M : Model) : M.Admissible 0 0 :=
  ⟨le_rfl,le_rfl,by simp⟩

theorem program_of_dim (h : ∀ i, (finrank ℝ (M.U i) : ℝ) ≤ a i) : a ∈ M.program :=
  mem_program_iff.mpr ⟨fun i => (Nat.cast_nonneg _).trans (h i),0,0,Admissible.zero _,
    fun i => by simpa [incident] using sub_nonpos.mpr (h i)⟩

theorem program_mono (ha : a ∈ M.program) (hle : a ≤ a') : a' ∈ M.program := by
  obtain ⟨ha,z,s,h,hD⟩ := mem_program_iff.mp ha
  exact mem_program_iff.mpr ⟨ha.trans hle,z,s,h,fun i =>
    (sub_le_sub_left (hle i) _).trans (hD i)⟩

theorem Admissible.convex (h : M.Admissible z s) (h' : M.Admissible w t)
    {r u : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u) (hs : r+u=1) :
    M.Admissible (r • z + u • w) (r*s+u*t) := by
  refine ⟨fun i => add_nonneg (mul_nonneg hr (h.ordinary i)) (mul_nonneg hu (h'.ordinary i)),
    add_nonneg (mul_nonneg hr h.star) (mul_nonneg hu h'.star),fun J E => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  have he := add_le_add (mul_le_mul_of_nonneg_left (h.rank J E) hr)
    (mul_le_mul_of_nonneg_left (h'.rank J E) hu)
  rw [← add_mul,hs,one_mul] at he
  exact le_trans (le_of_eq (by ring)) he

theorem convex_program (M : Model) : Convex ℝ M.program := by
  intro a ha b hb r u hr hu he
  obtain ⟨ha,z,s,h,hD⟩ := mem_program_iff.mp ha
  obtain ⟨hb,w,t,h',hD'⟩ := mem_program_iff.mp hb
  refine mem_program_iff.mpr ⟨fun i => add_nonneg (mul_nonneg hr (ha i)) (mul_nonneg hu (hb i)),
    _,_,h.convex h' hr hu he,fun i => ?_⟩
  rw [incident_linear,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  have hx := add_le_add (mul_le_mul_of_nonneg_left (hD i) hr)
    (mul_le_mul_of_nonneg_left (hD' i) hu)
  linarith [congrArg (fun x => x * (finrank ℝ (M.U i) : ℝ)) he]

end Model
end ThreeSensors
