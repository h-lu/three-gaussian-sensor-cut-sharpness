module

public import Solution.SingleDirection

/-! For two independent scalar tests the sum and either summand carry
independent information, even after giving the common label. Computing
a quotient observation both ways therefore costs zero normalized entropy. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.Asymp.PrivateData

variable {M : Model} {s : World} {J : (ℝ × ℝ) →ₗ[ℝ] M.X} (D : PrivateData s J)

def addForm : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ

theorem addForm_apply (t : ℝ × ℝ) : addForm t = t.1 + t.2 := rfl

theorem sum_positive : 0 < (D.T.obs addForm).h D.T.lab := by
  have hs : Function.Surjective addForm := fun r => ⟨(r,0),add_zero _⟩
  have he := D.T.full_rank D.full addForm
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Nat.cast_one] at he
  change 0 < (D.T.map addForm).ent
  exact zero_lt_one.trans_eq he.symm

def deviation (x : M.X) (k : Sensor) : Label D.T.sample :=
  Label.ker fun i t => (M.privateImage k).mkQ
    (addForm (D.T.X i t) • M.F x - D.b 2 i t)

theorem deviation_change (x : M.X) (k : Sensor) {i : Stage} {ω : s.Ω} {t u : D.T.sample.I i}
    (h : (D.deviation x k).rel i ω t u) :
    (addForm (D.T.X i t) - addForm (D.T.X i u)) • M.F x -
      (D.b 2 i t - D.b 2 i u) ∈ M.privateImage k := by
  rw [sub_smul,sub_sub_sub_comm]
  exact (Submodule.Quotient.eq _).mp h

theorem deviation_add (x : M.X) (k : Sensor)
    (hq : ∀ p r, addForm p = addForm r → M.reading 2 (J p) = M.reading 2 (J r)) :
    (D.deviation x k).h (D.T.obs addForm ⊓ D.T.lab) = 0 := by
  have ht := D.recover_from (j := 2) (A := D.T.obs addForm)
    (fun _ _ _ _ e => hq _ _ e)
  refine le_antisymm ((Label.h_le_of ?_).trans_eq ht) (Label.nonneg _ _)
  intro i ω t u he
  exact congrArg (M.privateImage k).mkQ
    (congrArg₂ (· - ·) (congrArg (· • M.F x) he.2.1) he.1)

theorem deviation_both (x : M.X) (j k : Sensor) (g : (ℝ × ℝ) →ₗ[ℝ] ℝ)
    (hi : Function.Injective (addForm.prod g))
    (hq : ∀ p r, addForm p = addForm r → M.reading 2 (J p) = M.reading 2 (J r))
    (hj : ∀ p r, g p = g r → M.reading j (J p) = M.reading j (J r))
    (hs : ∀ f : Sensor → Vec M.s, ∑ l, f l = f j + f k + f 2)
    (hd : ∀ p r, g p = g r →
        M.F (J p) - addForm p • M.F x = M.F (J r) - addForm r • M.F x) :
    (D.deviation x k).h D.T.lab = 0 := by
  apply Label.common_zero (D.T.independent_forms D.full hi) (D.deviation_add x k hq)
  have ht := D.recover_from (j := j) (A := D.T.obs g) (fun _ _ _ _ e => hj _ _ e)
  refine le_antisymm ((Label.h_le_of ?_).trans_eq ht) (Label.nonneg _ _)
  intro i ω t u he
  have heq (v : D.T.sample.I i) :
      (M.F (J (D.T.X i v)) - ∑ l, D.b l i v) -
        (M.F (J (D.T.X i v)) - addForm (D.T.X i v) • M.F x - D.b j i v) =
      addForm (D.T.X i v) • M.F x - D.b 2 i v - D.b k i v := by
    rw [hs (fun l => D.b l i v)]
    abel
  have hc := heq t
  rw [D.residual i ω t u he.2.2,hd _ _ he.2.1,show D.b j i t = D.b j i u from he.1,
    heq u] at hc
  have hv := congrArg (M.privateImage k).mkQ hc
  have hz (v : D.T.sample.I i) : (M.privateImage k).mkQ (D.b k i v) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (D.mem k i v)
  rw [map_sub _ _ (D.b k i u),map_sub _ _ (D.b k i t),hz,hz,sub_zero,sub_zero] at hv
  exact hv.symm

end ThreeSensors.Asymp.PrivateData
