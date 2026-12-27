module

public import Solution.SharedBlock

/-! Two arrangements of the same lifts. Independent copies are used
in the local samples, and one common copy in the kernel sample. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp
open Series

variable {M : Model} {a : Triple} {P : Setting M a}
  {Z : Locals P} {U R : Submodule ℝ M.X}

structure Extension (Z : Locals P) (U : Submodule ℝ M.X) where
  W : Locals P
  K : Series P.W M.X
  stable : ∀ j, (W j).Stable
  contains : ∀ j, (Z j).Below (W j)
  dim : ∀ j, (W j).ent = (Z j).ent + M.extDim a U j
  exterior : ∀ j, ((W j).map (M.outsideLocal a j)).ent = M.extDim a U j
  support : ∀ j i t, M.outsideLocal a j ((W j).X i t) ∈ U.map (M.exterior a j)
  common_support : ∀ i t, K.X i t ∈ U
  common_dim : K.ent = finrank ℝ U + (M.s : ℝ) - ∑ j, a j
  local_bound : ∀ j, (K.map (M.reading j)).Below (W j)

theorem LocalInputs.start (h : LocalInputs Z) (hc : Compatible Z (M.core a)) :
    Nonempty (Extension Z (M.core a)) := by
  let U := M.core a
  let K := (P.kernelTag U).map U.subtype
  refine ⟨Z,K,h.stable,fun j => (h.stable j).below,?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [M.dim_core,add_zero]
  · intro j
    rw [M.dim_core]
    exact zero_image _ (fun i t => (Submodule.Quotient.mk_eq_zero _).mpr (h.mem _ i t))
  · intro j i t
    rw [show M.outsideLocal a j ((Z j).X i t) = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr (h.mem j i t)]
    exact Submodule.zero_mem _
  · exact fun i t => ((P.kernelTag U).X i t).property
  · exact ((P.kernelTag U).ent_inj U.injective_subtype).trans
      (P.kernel_ent U le_rfl inf_le_left)
  · exact fun j => hc j (M.core_le_hidden a j)

namespace Extension
variable (X : Extension Z U) (b : M.Addition a U R) (T : Lift Z R)

def next (j : Sensor) := (X.W j).plus (T.T.map (Setting.component j R))

def shared := X.K.plus (T.T.map R.subtype)

include b in
theorem shared_ent : (X.shared T).ent =
    finrank ℝ (U ⊔ R : Submodule ℝ M.X) + (M.s : ℝ) - ∑ j, a j := by
  rw [shared,plus_block X.K T.T U R.subtype (M.extra a R) X.common_support
    (T.quotient.trans T.ent.symm) b.detectable,X.common_dim,T.ent,b.dim]
  ring

theorem absorbed {j : Sensor} (hj : R ≤ M.hidden a j) :
    (T.T.map (Setting.component j R)).Below (X.W j) :=
  (T.inside j hj).trans (X.contains j)

include b in
theorem dim_step (j : Sensor) :
    (X.next T j).ent = (Z j).ent + M.extDim a (U ⊔ R) j := by
  by_cases hj : R ≤ M.hidden a j
  · rw [next,(X.absorbed T hj).eq',M.dim_hidden a hj,X.dim]
  let L := (U.map (M.exterior a j)).comap (M.outsideLocal a j)
  have he (x : R) (hx : Setting.component j R x ∈ L) : M.extra a R x = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (b.new_reading hj x.property hx).2
  rw [next,plus_block (X.W j) T.T L (Setting.component j R) (M.extra a R)
    (X.support j) (T.quotient.trans T.ent.symm) he,T.ent,b.rank_step hj,X.dim,add_assoc]

include b in
theorem exterior_step (j : Sensor) :
    ((X.next T j).map (M.outsideLocal a j)).ent = M.extDim a (U ⊔ R) j := by
  rw [next,map_plus]
  by_cases hj : R ≤ M.hidden a j
  · rw [((X.absorbed T hj).map _).eq',M.dim_hidden a hj,X.exterior]
  let g := (M.outsideLocal a j).comp (Setting.component j R)
  have he (x : R) (hx : g x ∈ U.map (M.exterior a j)) : M.extra a R x = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (b.new_reading hj x.property hx).2
  rw [map_map,plus_block _ T.T (U.map (M.exterior a j)) g (M.extra a R)
    (X.support j) (T.quotient.trans T.ent.symm) he,T.ent,b.rank_step hj,X.exterior]

include X b T in
theorem extend : Nonempty (Extension Z (U ⊔ R)) := by
  refine ⟨X.next T,X.shared T,fun j => (X.stable j).plus (T.stable.map _),
    fun j => (X.contains j).more _,X.dim_step b T,X.exterior_step b T,
    ?_,?_,X.shared_ent b T,?_⟩
  · intro j i t
    change M.outsideLocal a j ((X.W j).X i t.1 +
      Setting.component j R (T.T.X i t.2)) ∈ _
    rw [map_add,Submodule.map_sup]
    exact Submodule.mem_sup.mpr ⟨_,X.support j i t.1,_,⟨_,(T.T.X i t.2).property,rfl⟩,rfl⟩
  · exact fun i t => Submodule.mem_sup.mpr
      ⟨_,X.common_support i t.1,_,(T.T.X i t.2).property,rfl⟩
  · intro j
    rw [shared,map_plus]
    exact (X.local_bound j).pair (T.stable.map (Setting.component j R)).below

end Extension
end ThreeSensors.Asymp
