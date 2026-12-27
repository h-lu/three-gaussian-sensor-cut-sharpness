module

public import Solution.LocalList

/-! One sequence of deterministic lists works for every prescribed
kernel experiment in a finite family. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module Filter
open scoped Topology
namespace ThreeSensors.Asymp.Setting
variable {M : Model} {a : Triple} (P : Setting M a) (j : Sensor)
  {U : Sample P.W}

def reads (D : Stage → Offsets M j) (x : ∀ i, U.I i → Vec (M.m j)) : Label U :=
  Label.select fun i => P.entries j (D i) x

def expense (D : Offsets M j) (x : ∀ i, U.I i → Vec (M.m j)) (K : Label U)
    (i : Stage) (v : Vec (M.m j)) : ℝ :=
  (P.entries j D (fun k t => x k t + v)).cost K i

theorem expense_eq (D : Offsets M j) (x : ∀ i, U.I i → Vec (M.m j)) (K : Label U)
    (i : Stage) (u : Stage → Vec (M.m j)) :
    P.expense j D x K i (u i) = (P.entries j D (fun k t => x k t + u k)).cost K i := by
  refine Label.cost_eq ?_ (fun _ => rfl)
  intro ω
  apply Setoid.ext
  intro t r
  exact (P.entries_rel j D (fun k t => x k t + u i) i ω t r).trans
    (P.entries_rel j D (fun k t => x k t + u k) i ω t r).symm

def Checks (D : Offsets M j) (x : ∀ i, U.I i → Vec (M.m j)) (K : Label U)
    (i : Stage) (ε : ℝ) : Prop :=
  ∀ v ∈ M.visible a j, ‖v‖ ≤ radius i → P.expense j D x K i v ≤ ε

theorem eventually_checks (D : Offsets M j) (x : ∀ i, U.I i → Vec (M.m j)) (K : Label U)
    {ε : ℝ} (h : ∀ u : Stage → Vec (M.m j), Tendsto u along (𝓝 0) →
      (∀ i, u i ∈ M.visible a j) → (P.entries j D (fun i t => x i t + u i)).h K < ε) :
    ∀ᶠ i in along, P.Checks j D x K i ε := by
  apply uniform_test ((M.visible a j).zero_mem)
  intro u hu hm
  filter_upwards [Label.cost_le _ _ (h u hu hm)] with i hi
  rwa [P.expense_eq]

def Predictable (D : Stage → Offsets M j) (x : ∀ i, U.I i → Vec (M.m j)) (K : Label U) :=
  ∀ u : Stage → Vec (M.m j), (∀ i, u i ∈ M.visible a j) →
    (∀ᶠ i in along, ‖u i‖ ≤ radius i) →
    (P.reads j D (fun i t => x i t + u i)).h K = 0

theorem predictable_of {D : Stage → Offsets M j} {x : ∀ i, U.I i → Vec (M.m j)}
    {K : Stage → Label U} {e : Stage → ℝ} (he : Tendsto e along (𝓝 0))
    (hc : ∀ᶠ i in along, P.Checks j (D i) x (K i) i (e i)) :
    P.Predictable j D x (Label.select K) := by
  intro u hm hu
  apply Label.zero_cost _ _ he
  filter_upwards [hc,hu] with i hi ht
  have h := hi (u i) (hm i) ht
  rw [P.expense_eq] at h
  refine le_trans (le_of_eq (Label.cost_eq ?_ ?_)) h <;> intro ω <;> rfl

structure Lists (R : Finset (Submodule ℝ M.X)) where
  D : Stage → Offsets M j
  zero : ∀ i, 0 ∈ D i
  local_test : P.Predictable j D (P.localGrid j).X (P.reads j D (P.localGrid j).X)
  kernel_test : ∀ r ∈ R, P.Predictable j D (P.kernelLocal j r).X (P.kernelLocal j r).lab

theorem lists (R : Finset (Submodule ℝ M.X)) (hr : ∀ r ∈ R, r ≤ M.F.ker) :
    Nonempty (P.Lists j R) := by
  let X := P.localGrid j
  let A (D : Offsets M j) := P.entries j D X.X
  let Y := P.kernelLocal j
  let test := fun i D ε => P.Checks j D X.X (A D) i ε ∧
    ∀ r ∈ R, P.Checks j D (Y r).X (Y r).lab i ε
  have h (ε : ℝ) (he : 0 < ε) :
      ∃ D, Legal M a j D ∧ ∀ᶠ i in along, test i D ε := by
    obtain ⟨D,hd,h'⟩ := P.entries_bound j X.X he
    refine ⟨D,hd,(P.eventually_checks j D X.X (A D) h').and ?_⟩
    apply (eventually_all_finset R).mpr
    intro r hR
    apply P.eventually_checks
    exact fun u hu hm => lt_of_eq_of_lt (P.entries_kernel j D hd hu hm (hr r hR)) he
  obtain ⟨D,hd,e,he,hc⟩ := diagonal_test test h
  refine ⟨D,fun i => (hd i).1,P.predictable_of j (K := fun i => A (D i)) he
    (hc.mono fun _ hi => hi.1),fun r hR => ?_⟩
  exact P.predictable_of j (K := fun _ => (Y r).lab) he (hc.mono fun _ hi => hi.2 _ hR)

end ThreeSensors.Asymp.Setting
