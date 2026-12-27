module

public import Solution.EntropyFiber

/-! Independent products of three local samples with possibly different
reading spaces. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp.Series

variable {s : World} {E : Sensor → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

abbrev coord (E : Sensor → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (i : Sensor) :
    ((i : Sensor) → E i) →ₗ[ℝ] E i := LinearMap.proj i

def combine (E : Sensor → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] :
    ((E 0 × E 1) × E 2) →ₗ[ℝ] ((i : Sensor) → E i) :=
  ((LinearMap.single ℝ E 0).coprod (LinearMap.single ℝ E 1)).coprod (LinearMap.single ℝ E 2)

def unpack (E : Sensor → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] :=
  ((coord E 0).prod (coord E 1)).prod (coord E 2)

theorem combine_unpack : (combine E).comp (unpack E) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  change (Pi.single 0 (x 0) + Pi.single 1 (x 1) + Pi.single 2 (x 2) :
    (j : Sensor) → E j) i = x i
  fin_cases i <;> simp

theorem combine0 (p : (E 0 × E 1) × E 2) : combine E p 0 = p.1.1 := by
  simp [combine,LinearMap.single_apply]

theorem combine1 (p : (E 0 × E 1) × E 2) : combine E p 1 = p.1.2 := by
  simp [combine,LinearMap.single_apply]

theorem combine2 (p : (E 0 × E 1) × E 2) : combine E p 2 = p.2 := by
  simp [combine,LinearMap.single_apply]

theorem combine_injective : Function.Injective (combine E) := by
  intro p q h
  exact Prod.ext (Prod.ext (by simpa only [combine0] using congrFun h 0)
    (by simpa only [combine1] using congrFun h 1)) (by simpa only [combine2] using congrFun h 2)

def triple (X : ∀ i, Series s (E i)) := ((X 0).prod (X 1)).prod (X 2)
def pack (X : ∀ i, Series s (E i)) := (triple X).map (combine E)

variable (X : ∀ i, Series s (E i))

theorem pack_ent : (pack X).ent = ∑ i, (X i).ent := by
  rw [pack,ent_inj _ combine_injective,triple,ent_prod,ent_prod,Fin.sum_univ_three]

theorem pack_stable (hx : ∀ i, (X i).Stable) : (pack X).Stable :=
  (((hx 0).prod (hx 1)).prod (hx 2)).map _

theorem below_pack {T : Series s ((i : Sensor) → E i)}
    (h : ∀ i, (T.map (coord E i)).Below (X i)) : T.Below (pack X) := by
  have hp : (T.map (unpack E)).Below (triple X) := by
    have h01 : (T.map ((coord E 0).prod (coord E 1))).Below ((X 0).prod (X 1)) :=
      joint_below (T := T.map ((coord E 0).prod (coord E 1))) (X := X 0) (Y := X 1) (h 0) (h 1)
    exact joint_below (T := T.map (unpack E)) (X := (X 0).prod (X 1)) (Y := X 2) h01 (h 2)
  have he := hp.map (combine E)
  rw [map_map,combine_unpack,map_id] at he
  exact he

theorem pack_below (Y : ∀ i, Series s (E i)) (h : ∀ i, (X i).Below (Y i)) :
    (pack X).Below (pack Y) := (((h 0).prod (h 1)).prod (h 2)).map _

theorem pack_coord (hx : ∀ i, (X i).Stable) (j : Sensor) :
    ((pack X).map (coord E j)).Below (X j) := by
  let A := (X 0).prod (X 1)
  let B := X 2
  let f := LinearMap.fst ℝ (E 0 × E 1) (E 2)
  have ha := fst_below ((hx 0).prod (hx 1)).below B
  rw [pack,map_map]
  fin_cases j
  · change ((triple X).map ((coord E 0).comp (combine E))).Below (X 0)
    have he : (coord E 0).comp (combine E) = (LinearMap.fst ℝ (E 0) (E 1)).comp f :=
      LinearMap.ext combine0
    rw [he]
    exact (ha.map (LinearMap.fst ℝ (E 0) (E 1))).trans (fst_below (hx 0).below (X 1))
  · change ((triple X).map ((coord E 1).comp (combine E))).Below (X 1)
    have he : (coord E 1).comp (combine E) = (LinearMap.snd ℝ (E 0) (E 1)).comp f :=
      LinearMap.ext combine1
    rw [he]
    exact (ha.map (LinearMap.snd ℝ (E 0) (E 1))).trans (snd_below (hx 1).below (X 0))
  · change ((triple X).map ((coord E 2).comp (combine E))).Below (X 2)
    have he : (coord E 2).comp (combine E) = LinearMap.snd ℝ (E 0 × E 1) (E 2) :=
      LinearMap.ext combine2
    rw [he]
    exact snd_below (hx 2).below A

theorem pack_point (j : Sensor) (i : Stage) (u v : (pack X).sample.I i) (ω : s.Ω)
    (h : (pack X).lab.rel i ω u v) :
    ∃ t r, (pack X).X i u j = (X j).X i t ∧ (pack X).X i v j = (X j).X i r ∧
      (X j).lab.rel i ω t r := by
  fin_cases j
  · exact ⟨u.1.1,v.1.1,combine0 _,combine0 _,h.1.1⟩
  · exact ⟨u.1.2,v.1.2,combine1 _,combine1 _,h.1.2⟩
  · exact ⟨u.2,v.2,combine2 _,combine2 _,h.2⟩

theorem pack_mem (P : ∀ i, Submodule ℝ (E i)) (h : ∀ j i t, (X j).X i t ∈ P j)
    (j : Sensor) (i : Stage) (t : (pack X).sample.I i) : (pack X).X i t j ∈ P j := by
  fin_cases j
  · change combine E ((triple X).X i t) 0 ∈ P 0
    rw [combine0]
    exact h 0 i t.1.1
  · change combine E ((triple X).X i t) 1 ∈ P 1
    rw [combine1]
    exact h 1 i t.1.2
  · change combine E ((triple X).X i t) 2 ∈ P 2
    rw [combine2]
    exact h 2 i t.2

end ThreeSensors.Asymp.Series
