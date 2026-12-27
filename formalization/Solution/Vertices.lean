module

public import Solution.Cuts
public import Solution.ClosedProgram
import Mathlib.Analysis.Convex.KreinMilman

/-! A minimal point lies on a compact face. This allows the vertex test to be
proved without an artificial upper bound on prices or the unbounded polyhedron. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Module

namespace ThreeSensors.Model
variable {M : Model} {a : Triple}

def tightFace (M : Model) (a : Triple) : Set Triple :=
  {b ∈ M.cuts | ∀ S : Finset Sensor, M.tight a S → M.tight b S}

theorem mem_tightFace (h : a ∈ M.cuts) : a ∈ M.tightFace a := ⟨h,fun _ => id⟩

theorem closed_tightFace (M : Model) (a : Triple) : IsClosed (M.tightFace a) := by
  simp only [tightFace,tight,Set.ofPred_and,Set.ofPred_forall]
  exact M.closed_cuts.inter (isClosed_iInter fun S =>
    isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)

theorem convex_tightFace (M : Model) (a : Triple) : Convex ℝ (M.tightFace a) := by
  rintro b ⟨hb,hb'⟩ c ⟨hc,hc'⟩ r t hr ht he
  refine ⟨M.convex_cuts hb hc hr ht he,fun S hS => ?_⟩
  unfold tight
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show ∑ i ∈ S, b i = _ from hb' S hS,show ∑ i ∈ S, c i = _ from hc' S hS,
    ← add_mul,he,one_mul]

theorem compact_tightFace (ha : a ∈ M.minimal) : IsCompact (M.tightFace a) := by
  refine (isCompact_Icc (a := 0) (b := fun _ => (M.s : ℝ))).of_isClosed_subset
    (M.closed_tightFace _) ?_
  rintro b ⟨hb,hb'⟩
  refine ⟨cuts_nonneg hb,fun i => ?_⟩
  obtain ⟨S,hi,hS⟩ := (minimal_iff ha.1).mp ha i
  exact ((Finset.single_le_sum (f := b) (fun i _ => cuts_nonneg hb i) hi).trans_eq
    (hb' S hS)).trans (Nat.cast_le.mpr (M.cutRank_le _))

theorem extreme_tightFace (M : Model) (a : Triple) : IsExtreme ℝ M.cuts (M.tightFace a) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro b hb c hc _ ⟨_,hx⟩ ⟨r,t,hr,ht,he,rfl⟩
  refine ⟨hb,fun S hS => ?_⟩
  have hx' := hx S hS
  unfold tight at hx' ⊢
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum] at hx'
  refine le_antisymm (le_of_not_gt ?_) (hb S)
  intro h
  have hl := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h hr)
    (mul_le_mul_of_nonneg_left (hc S) ht.le)
  rw [← add_mul,he,one_mul,hx'] at hl
  exact lt_irrefl _ hl

theorem tightFace_subset_program (h : M.cuts.extremePoints ℝ ⊆ M.program)
    (ha : a ∈ M.minimal) : M.tightFace a ⊆ M.program := by
  rw [← closure_convexHull_extremePoints (compact_tightFace ha) (M.convex_tightFace a)]
  exact closure_minimal (convexHull_min
    ((M.extreme_tightFace a).extremePoints_subset_extremePoints.trans h)
      M.convex_program) M.closed_program

theorem cuts_subset_program_iff (M : Model) :
    M.cuts ⊆ M.program ↔ M.cuts.extremePoints ℝ ⊆ M.program := by
  refine ⟨fun h => extremePoints_subset.trans h,fun h a ha => ?_⟩
  obtain ⟨b,hb,hle⟩ := exists_minimal_le ha
  exact program_mono (tightFace_subset_program h hb (mem_tightFace hb.1)) hle

end ThreeSensors.Model
