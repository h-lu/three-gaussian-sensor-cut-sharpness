module

public import Solution.ScalarGrid
public import Solution.Sequence

/-! A common refinement of the precision sequence. The directed index
keeps finitely many real coefficients at each stage. Every fixed finite
collection is included eventually. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real
open scoped Topology
namespace ThreeSensors.Asymp

abbrev Stage := Finset ℝ × ℕ
abbrev along : Filter Stage := (Ultrafilter.of atTop : Ultrafilter Stage)

theorem after {P : Stage → Prop} (i : Stage) (h : ∀ j, i ≤ j → P j) : ∀ᶠ j in along, P j :=
  (eventually_atTop.mpr ⟨i,h⟩).filter_mono (Ultrafilter.of_le _)

theorem grows : Tendsto (fun j : Stage => j.2) along atTop :=
  tendsto_atTop.mpr fun n => after (∅,n) fun _ e => e.2

def width (i : Stage) : ℝ := (i.2 : ℝ) + 1
theorem width_pos (i : Stage) : 0 < width i := by unfold width; positivity

theorem width_top : Tendsto width along atTop := by
  exact tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp grows)

theorem shrink : Tendsto (fun i => 1 / width i) along (𝓝 0) :=
  tendsto_const_nhds.div_atTop width_top

theorem converge_bounded {f : Stage → ℝ} {a b : ℝ}
    (h : ∀ᶠ i in along, f i ∈ Set.Icc a b) :
    Tendsto f along (𝓝 (limUnder along f)) := by
  apply tendsto_nhds_limUnder
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds
    ((Ultrafilter.of (atTop : Filter Stage)).map f)
    (s := Set.Icc a b) (by rw [Ultrafilter.coe_map,le_principal_iff]; exact h)
  rw [Ultrafilter.coe_map] at hx
  exact ⟨x,hx⟩

structure Scale where
  b : Stage → ℝ
  G : Stage → ScalarGrid
  pos : ∀ i, 0 < b i
  tendsto : Tendsto b along atTop
  good : ∀ i, (G i).Good (insert 1 i.1) (i.2+1)
    (1+1/width i) (width i) (1/width i) (b i)

namespace Scale
variable (s : Scale)

def unit (i : Stage) := s.b i * log 2

theorem unit_pos (i : Stage) : 0 < s.unit i := mul_pos (s.pos i) log_two_pos

theorem unit_top : Tendsto s.unit along atTop := s.tendsto.atTop_mul_const log_two_pos

theorem exp_unit (i : Stage) : exp (s.unit i) = 2 ^ s.b i := by
  rw [unit,mul_comm,rpow_def_of_pos (by norm_num)]

abbrev A (i : Stage) := (s.G i).A
abbrev B (i : Stage) := (s.G i).B

theorem cap (i : Stage) : ((s.B i).card:ℝ) ≤ exp (s.unit i) := by
  rw [s.exp_unit]
  exact (s.good i).out

theorem subset (i : Stage) : s.A i ⊆ s.B i := by
  intro x hx
  simpa using (s.good i).covers 1 (Nat.le_add_left _ _) (fun _ => 1)
    (fun _ => Finset.mem_insert_self _ _) (fun _ => x) (fun _ => hx)

theorem card_pos (i : Stage) : 0 < ((s.A i).card:ℝ) := by
  exact_mod_cast Finset.card_pos.mpr (s.G i).nonempty

theorem log_le (i : Stage) : log (s.A i).card ≤ s.unit i :=
  (log_le_iff_le_exp (s.card_pos i)).mpr
    ((Nat.cast_le.mpr (Finset.card_le_card (s.subset i))).trans (s.cap i))

theorem log_tendsto : Tendsto (fun i => log (s.A i).card / s.unit i) along (𝓝 1) := by
  have ht : Tendsto (fun i => 1 / (1 + 1/width i)) along (𝓝 1) := by
    simpa only [add_zero,div_one] using! (tendsto_const_nhds (x := (1:ℝ))).div
      ((tendsto_const_nhds (x := (1:ℝ))).add shrink) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    (.of_forall fun i => ?_) (.of_forall fun i => (div_le_one (s.unit_pos i)).mpr (s.log_le i))
  have := width_pos i
  rw [div_le_div_iff₀ (by positivity) (s.unit_pos i),one_mul,mul_comm (log _)]
  exact (s.good i).large

theorem linear_form {d : ℕ} (c : Fin d → ℝ) :
    ∀ᶠ i in along, ∀ x : Fin d → s.A i, ∑ j, c j * (x j).val ∈ s.B i := by
  classical
  apply after (Finset.univ.image c,d)
  intro i hi x
  exact (s.good i).covers d (Nat.le_succ_of_le hi.2) c
    (fun j => Finset.mem_insert_of_mem (hi.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j))))
    (fun j => (x j).val) (fun j => (x j).property)

end Scale

variable {M : Model} {a : Triple}
structure Process (M : Model) (a : Triple) extends Scale where
  c : Stage → M.Policy
  finite : ∀ i, M.FiniteLengths (c i)
  meets : ∀ i, M.MSE (b i) (c i)
  upper : ∀ j, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in along, M.lengths (c i) j / b i ≤ a j + ε

theorem process (ha : a ∈ M.sequential M.MSE) : Nonempty (Process M a) := by
  obtain ⟨r,hr⟩ := Model.sequential_iff_run.mp ha
  have ex (i : Stage) : ∃ n : ℕ, i.2 ≤ n ∧ ∃ G : ScalarGrid,
      G.Good (insert 1 i.1) (i.2+1) (1+1/width i) (width i) (1/width i) (r.b n) := by
    have := width_pos i
    exact ((eventually_ge_atTop i.2).and (r.tendsto.eventually (ScalarGrid.exists_good _ _
      (lt_add_of_pos_right _ (by positivity)) this (by positivity)))).exists
  choose n hn G hG using ex
  have ht := tendsto_atTop_mono hn grows
  exact ⟨⟨r.b ∘ n,G,fun i => r.pos _,r.tendsto.comp ht,hG⟩,
    r.c ∘ n,fun _ => r.finite _,fun _ => r.meets _,fun j ε he => ht.eventually (hr j ε he)⟩

end ThreeSensors.Asymp
