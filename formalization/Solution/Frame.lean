module

public import Solution.LocalOffsets
public import Solution.TranslateCode

/-! Compress each reading to coordinates on Uᵢ. Only the quotient projection
and a left inverse to B are used to test the diameter of a cell. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Model

def uDim (M : Model) (i : Sensor) : ℕ := finrank ℝ (M.U i)

structure Frame (M : Model) (e : ℕ) where
  π : M.EquationSpace →ₗ[ℝ] Coords e
  ker : π.ker = M.B.range
  read : M.EquationSpace →ₗ[ℝ] Vec M.s
  inverse : ∀ v, read (M.B v) = v
  put : (i : Sensor) → Coords (M.uDim i) →ₗ[ℝ] M.EquationSpace
  get : (i : Sensor) → M.EquationSpace →ₗ[ℝ] Coords (M.uDim i)
  recover : ∀ i, ∀ v ∈ M.U i, put i (get i v) = v

theorem frame (M : Model) : ∃ e, Nonempty (M.Frame e) := by
  let e := finrank ℝ (M.EquationSpace ⧸ M.B.range)
  let r := (coordEquiv (M.EquationSpace ⧸ M.B.range)).symm
  obtain ⟨L,hL⟩ := M.B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr M.injective_B)
  let f (i : Sensor) := coordEquiv (M.U i)
  choose g hg using fun i => (f i).symm.toLinearMap.exists_extend
  refine ⟨e,⟨r.toLinearMap.comp M.D,?_,L,fun v => DFunLike.congr_fun hL v,
    fun i => (M.U i).subtype.comp (f i).toLinearMap,g,?_⟩⟩
  · rw [LinearMap.ker_comp,LinearMap.ker_eq_bot.mpr r.injective,
      Submodule.comap_bot,M.ker_D]
  · intro i v hv
    have he : g i v = (f i).symm ⟨v,hv⟩ := DFunLike.congr_fun (hg i) (⟨v,hv⟩ : M.U i)
    exact congrArg Subtype.val ((congrArg (f i) he).trans ((f i).apply_symm_apply _))

namespace Frame
variable {M : Model} {e : ℕ} (A : M.Frame e)

def localMap (i : Sensor) := (A.get i).comp (M.localA i)
def observed (i : Sensor) (x : M.X) := A.localMap i (M.reading i x)

theorem sum_put (x : M.X) :
    ∑ i, A.put i (A.observed i x) = M.B (M.F x) := by
  rw [← M.A_val,← M.sum_localA]
  exact Finset.sum_congr rfl fun i _ => A.recover i _ (M.localA_mem i _)

theorem kill (v : Vec M.s) : A.π (M.B v) = 0 :=
  LinearMap.mem_ker.mp (A.ker.symm ▸ (show M.B v ∈ M.B.range from ⟨v,rfl⟩))

/-- One constant suffices for all three sensors and all resolutions. -/
structure Bound (A : M.Frame e) (K : ℝ) : Prop where
  pos : 0 < K
  proj : ∀ i x, ‖A.π (A.put i x)‖ ≤ K * ‖x‖
  read : ∀ i x, ‖A.read (A.put i x)‖ ≤ K * ‖x‖
  localMap : ∀ i x, ‖A.localMap i x‖ ≤ K * ‖x‖

theorem bound : ∃ K, A.Bound K := by
  choose a ha ha' using fun i => upper_linear (A.π.comp (A.put i))
  choose b hb hb' using fun i => upper_linear (A.read.comp (A.put i))
  choose c hc hc' using fun i => upper_linear (A.localMap i)
  obtain ⟨K,hK⟩ := Finite.bddAbove_range (fun i => a i + b i + c i)
  have he i : a i + b i + c i ≤ K := hK (Set.mem_range_self i)
  refine ⟨K,lt_of_lt_of_le (add_pos (add_pos (ha 0) (hb 0)) (hc 0)) (he 0),
    fun i x => (ha' i x).trans ?_,fun i x => (hb' i x).trans ?_,fun i x => (hc' i x).trans ?_⟩
  all_goals exact mul_le_mul_of_nonneg_right (by linarith [he i,ha i,hb i,hc i]) (norm_nonneg _)

end Frame
end ThreeSensors.Model
