module

public import Solution.Expect
public import Solution.GridLists
public import Solution.ProductEntropy

/-! Varying finite sample spaces of bounded logarithmic size. A label is
a measurable family of partitions over the common probability space. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
namespace ThreeSensors.Asymp

def MeasRelation {Ω I : Type} [MeasurableSpace Ω] (R : Ω → Setoid I) : Prop :=
  ∀ i j, MeasurableSet {ω | R ω i j}

namespace MeasRelation
variable {Ω I J : Type} [MeasurableSpace Ω] {P Q : Ω → Setoid I}

theorem constant (P : Setoid I) : MeasRelation (fun _ : Ω => P) := by
  intro i j
  by_cases h : P i j <;> simp [h]

theorem inf (hp : MeasRelation P) (hq : MeasRelation Q) :
    MeasRelation (fun ω => P ω ⊓ Q ω) := fun i j => (hp i j).inter (hq i j)

theorem prod {Q : Ω → Setoid J} (hp : MeasRelation P) (hq : MeasRelation Q) :
    MeasRelation (fun ω => (P ω).prod (Q ω)) :=
  fun i j => (hp i.1 j.1).inter (hq i.2 j.2)

theorem fiber [Finite I] (hp : MeasRelation P) (R : Setoid I) :
    MeasurableSet {ω | P ω = R} := by
  simp only [Setoid.ext_iff,Set.ofPred_forall]
  refine MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j => ?_))
  by_cases h : R i j
  · simpa [h] using hp i j
  · simpa [h,Set.compl_ofPred] using (hp i j).compl

theorem eval [Finite I] {E : Type*} [MeasurableSpace E] (hp : MeasRelation P) (f : Setoid I → E) :
    Measurable (fun ω => f (P ω)) := by
  let : Finite (Setoid I) := Finite.of_injective (fun R : Setoid I => R.r)
    (fun _ _ e => Setoid.ext (fun i j => (congrFun (congrFun e i) j).to_iff))
  intro s _
  have e : (fun ω => f (P ω)) ⁻¹' s = ⋃ R : {R : Setoid I // f R ∈ s}, {ω | P ω = R.val} := by
    ext ω
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩,fun h => by
      obtain ⟨R,hR⟩ := Set.mem_iUnion.mp h
      change f (P ω) ∈ s
      exact (show P ω = R.val from hR).symm ▸ R.property⟩
  rw [e]
  exact MeasurableSet.iUnion fun R => hp.fiber R.val

end MeasRelation

structure Sample (s : World) where
  I : Stage → Type
  [finite : ∀ i, Fintype (I i)]
  [nonempty : ∀ i, Nonempty (I i)]
  bound : ∃ C : ℝ, ∀ i, log (Fintype.card (I i)) ≤ C * s.unit i

attribute [instance] Sample.finite Sample.nonempty

namespace Sample
variable {s : World}

def cube (s : World) (d : ℕ) : Sample s where
  I := s.Cube d
  bound := ⟨d,s.cube_le d⟩

def prod (U V : Sample s) : Sample s where
  I i := U.I i × V.I i
  bound := by
    obtain ⟨A,hA⟩ := U.bound
    obtain ⟨B,hB⟩ := V.bound
    refine ⟨A+B,fun i => ?_⟩
    rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity),add_mul]
    exact add_le_add (hA _) (hB _)

end Sample

structure Label {s : World} (U : Sample s) where
  rel : ∀ i, s.Ω → Setoid (U.I i)
  meas : ∀ i, MeasRelation (rel i)

namespace Label
variable {s : World} {U V : Sample s} {E : Type*}

theorem rel_injective : Function.Injective (rel (U := U)) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases h
  rfl

instance : PartialOrder (Label U) := PartialOrder.lift _ rel_injective
instance : SemilatticeInf (Label U) where
  inf L K := ⟨fun i ω => L.rel i ω ⊓ K.rel i ω,fun i => (L.meas i).inf (K.meas i)⟩
  inf_le_left _ _ _ _ := inf_le_left
  inf_le_right _ _ _ _ := inf_le_right
  le_inf _ _ _ he hf i ω := le_inf (he i ω) (hf i ω)

def constant (R : ∀ i, Setoid (U.I i)) : Label U :=
  ⟨fun i _ => R i,fun _ => MeasRelation.constant _⟩

def ker (f : ∀ i, U.I i → E) : Label U := constant (fun i => Setoid.ker (f i))

def obs [MeasurableSpace E] [MeasurableEq E] (f : ∀ i, U.I i → s.Ω → E)
    (hf : ∀ i a, Measurable (f i a)) : Label U :=
  ⟨fun i ω => Setoid.ker (fun a => f i a ω),
    fun i a b => measurableSet_eq_fun (hf i a) (hf i b)⟩

instance : OrderTop (Label U) where
  top := constant (fun _ => ⊤)
  le_top _ _ _ := le_top

instance : OrderBot (Label U) where
  bot := constant (fun _ => ⊥)
  bot_le _ _ _ := bot_le

def prod (L : Label U) (K : Label V) : Label (U.prod V) :=
  ⟨fun i ω => (L.rel i ω).prod (K.rel i ω),fun i => (L.meas i).prod (K.meas i)⟩

def pull (L : Label U) (p : ∀ i, V.I i → U.I i) : Label V :=
  ⟨fun i ω => Setoid.comap (p i) (L.rel i ω),fun i a b => L.meas i (p i a) (p i b)⟩

@[ext] theorem ext {P Q : Label U}
    (h : ∀ i ω a b, P.rel i ω a b ↔ Q.rel i ω a b) : P = Q :=
  rel_injective (funext fun i => funext fun ω => Setoid.ext (h i ω))

theorem le_iff {P Q : Label U} :
    P ≤ Q ↔ ∀ i ω a b, P.rel i ω a b → Q.rel i ω a b :=
  ⟨fun h i ω _ _ e => h i ω e,fun h i ω _ _ => h i ω _ _⟩

end Label
end ThreeSensors.Asymp
