module

public import Solution.Program
import Mathlib.Tactic.FinCases

/-! The seven ordinary blocks and their incident sums. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Block

def all : Block := ⟨Finset.univ,Finset.univ_nonempty⟩
def pair (i j : Sensor) : Block := ⟨{i,j},by simp⟩

@[simp] theorem all_val : all.val = Finset.univ := rfl
@[simp] theorem pair_val (i j : Sensor) : (pair i j).val = {i,j} := rfl

theorem enum (S : Block) :
    S = all ∨ S = pair 0 1 ∨ S = pair 0 2 ∨ S = pair 1 2 ∨
    S = single 0 ∨ S = single 1 ∨ S = single 2 := by
  revert S
  decide

theorem univ : (Finset.univ : Finset Block) =
    {all,pair 0 1,pair 0 2,pair 1 2,single 0,single 1,single 2} := by
  ext S
  simp only [Finset.mem_univ,true_iff,Finset.mem_insert,Finset.mem_singleton]
  exact enum S

theorem sum (f : Block → ℝ) :
    ∑ S, f S = f all + (f (pair 0 1) + (f (pair 0 2) + (f (pair 1 2) +
      (f (single 0) + (f (single 1) + f (single 2)))))) := by
  rw [univ]
  repeat' rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

def weights (t p q r x y z : ℝ) (S : Block) :=
  if S = all then t else if S = pair 0 1 then p else if S = pair 0 2 then q
  else if S = pair 1 2 then r else if S = single 0 then x else if S = single 1 then y else z

section
variable (t p q r x y z : ℝ)
local notation "w" => weights t p q r x y z

@[simp] theorem w_all : (w) all = t := by simp [weights]
@[simp] theorem w01 : (w) (pair 0 1) = p := by simp [weights,show pair 0 1 ≠ all by decide]
@[simp] theorem w02 : (w) (pair 0 2) = q := by
  simp +decide [weights]
@[simp] theorem w12 : (w) (pair 1 2) = r := by
  simp +decide [weights]
@[simp] theorem w0 : (w) (single 0) = x := by
  simp +decide [weights]
@[simp] theorem w1 : (w) (single 1) = y := by
  simp +decide [weights]
@[simp] theorem w2 : (w) (single 2) = z := by
  simp +decide [weights]

theorem incident0 : incident (w) 0 = t + p + q + x := by
  rw [incident,sum]
  simp
  ring
theorem incident1 : incident (w) 1 = t + p + r + y := by
  rw [incident,sum]
  simp
  ring
theorem incident2 : incident (w) 2 = t + q + r + z := by
  rw [incident,sum]
  simp
  ring
end

def take (J : Finset Block) (S : Block) (x : ℝ) := if S ∈ J then x else 0

theorem sum_on (J : Finset Block) (t p q r x y z : ℝ) :
    ∑ S ∈ J, weights t p q r x y z S =
      take J all t + take J (pair 0 1) p + take J (pair 0 2) q + take J (pair 1 2) r +
      take J (single 0) x + take J (single 1) y + take J (single 2) z := by
  have ht := sum (fun S => take J S (weights t p q r x y z S))
  simp only [take,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at ht
  simp only [take,add_assoc,ht,w_all,w01,w02,w12,w0,w1,w2]

end ThreeSensors.Block
