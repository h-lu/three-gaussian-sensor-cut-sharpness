module

public import Solution.LayerBits
public import Solution.LabelEquality

/-! Implementation of a fixed exact code by a deterministic refinement
on one physical observation, at every prescribed scale and precision. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.FieldCode.Exact
open Model
variable {M : Model} {K : FieldOfData} [FiniteDimensional ℚ K] {l : ℕ}
  {a : Triple} (e : Exact M K l a)

include e in
theorem refinable (h : Defined M K) (hl : 0 < l) (ha : 0 ≤ a) : a ∈ M.refinable := by
  have hd : 0 < finrank ℚ K := finrank_pos
  obtain ⟨p,hp,hsupport⟩ := h.rounded_support
  obtain ⟨d,hD,he⟩ := e.denominator
  obtain ⟨C,hC,hmod⟩ := e.modulus h d hD
  obtain ⟨g,hg⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  obtain ⟨H,hH,ht⟩ := h.target_bound
  obtain ⟨R,_,hR⟩ := multiplier K
  obtain ⟨u,hu⟩ := precision_choice hl hd (H * R)
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (fun i =>
    1 + (p : ℝ)*finrank ℚ K*M.m i*l + (g+u)*e.size i)
  refine ⟨ha,B,fun S _ b hb => ?_⟩
  obtain ⟨n,A,hA,hAb,hgain,hn⟩ := hu b hb
  let Q := (2 : ℕ)^n
  have hQ : 0 < Q := by unfold Q; positivity
  obtain ⟨δ,hδ,hs,hshort,hsmall⟩ := hR Q hQ
  have hnz : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ
  have hQ' : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hstep : H * |(δ : ℝ)| * A ≤ Q :=
    gain_bound hQ' hH hA (by simpa [Q] using hgain) hsmall
  let s (j : Fin l) := scaleAt Q δ S A j.val
  obtain ⟨L,hL,hlen⟩ := e.packets hp g n d δ s
  refine ⟨L,fun x y hxy hi => ?_,fun i v => ?_⟩
  · have heq := hL x y hxy
    let w := stack K s x - stack K s y
    let z (j : Fin l) := s j • (x-y)
    have hw (j : Fin l) : Near (layer w j) (z j).val := near_layer s x y j
    have hz : w ∈ batchDomain M K l := fun j =>
      hsupport (z j) _ (hw j) (e.same_raw heq j)
    have hr := hmod hQ' (larger_power hg n) hδ hshort hz (e.same_reports he hs heq)
    rw [← hAb]
    refine iterate_layers hQ' hnz hA hstep hi (fun j hj => ?_)
    have hpred : ∀ i, |(δ : ℝ) * M.F (z j) i| ≤ Q := by
      unfold z
      rw [map_smul,map_sub]
      exact hj
    have hu' := ht _ _ (hw j) (hr j _ (hw j) hpred)
    unfold z at hu'
    rw [map_smul,map_sub] at hu'
    exact hu'
  · rw [hlen]
    exact (length_bound hl hd (e.budget i) hb hn).trans
      (add_le_add_right (hB (Set.mem_range_self i)) _)

end ThreeSensors.FieldCode.Exact
