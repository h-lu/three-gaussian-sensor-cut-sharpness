module

public import Solution.Program

/-! Aggregate digit differences and the rational direction classes they can
occupy. A mixed pair on a rational line is counted using one coordinate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Offsets

abbrev Kind := Option Block
abbrev Counts := Kind → ℕ
abbrev Slot (l : Counts) := (ν : Kind) × Fin (l ν)
abbrev Coeff (l : Counts) := Slot l → ℤ × ℤ

def rat (v : ℤ × ℤ) : ℚ × ℚ := (v.1,v.2)

@[simp] theorem rat_zero : rat 0 = 0 := by simp [rat]

theorem rat_inj : Function.Injective rat := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [rat] using h

def axis (k : ℕ) := Finset.Icc (-3*(2:ℤ)^k) (3*2^k)
def square (k : ℕ) := axis k ×ˢ axis k

theorem mem_axis {z : ℤ} {k : ℕ} : z ∈ axis k ↔ |z| ≤ 3*2^k := by
  rw [axis,Finset.mem_Icc,abs_le,neg_mul]

@[simp] theorem zero_axis (k : ℕ) : (0:ℤ) ∈ axis k := by
  rw [mem_axis,abs_zero]
  positivity

theorem card_axis (k : ℕ) : (axis k).card ≤ 2^(k+3) := by
  rw [axis,Int.card_Icc,Int.toNat_le,pow_add]
  push_cast
  have h : 0 < (2:ℤ)^k := by positivity
  omega

open Classical in
def onPlane (k : ℕ) (E : Plane) := (square k).filter fun v => rat v ∈ E

theorem mem_onPlane {v : ℤ × ℤ} {k : ℕ} {E : Plane} :
    v ∈ onPlane k E ↔ v ∈ square k ∧ rat v ∈ E := by
  classical
  exact Finset.mem_filter

theorem card_onPlane (k : ℕ) (E : Plane) :
    (onPlane k E).card ≤ (2^(k+3))^finrank ℚ E := by
  classical
  rcases plane_cases E with rfl|⟨t,rfl⟩|rfl|rfl
  · rw [finrank_bot,pow_zero]
    refine Finset.card_le_one.mpr fun x hx y hy => rat_inj ?_
    have hx' : rat x = 0 := (mem_onPlane.mp hx).2
    have hy' : rat y = 0 := (mem_onPlane.mp hy).2
    exact hx'.trans hy'.symm
  · rw [dim_slope,pow_one]
    apply le_trans _ (card_axis k)
    refine Finset.card_le_card_of_injOn Prod.fst (fun v hv =>
      (Finset.mem_product.mp (mem_onPlane.mp hv).1).1) ?_
    intro v hv w hw he
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (mem_onPlane.mp hv).2
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (mem_onPlane.mp hw).2
    have h : a = b := by
      have e := congrArg Prod.fst ha
      have f := congrArg Prod.fst hb
      simpa [rat,he] using e.trans ((congrArg (Int.cast : ℤ → ℚ) he).trans f.symm)
    exact rat_inj (ha.symm.trans (h ▸ hb))
  · rw [dim_vertical,pow_one]
    apply le_trans _ (card_axis k)
    refine Finset.card_le_card_of_injOn Prod.snd (fun v hv =>
      (Finset.mem_product.mp (mem_onPlane.mp hv).1).2) ?_
    intro v hv w hw he
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp (mem_onPlane.mp hv).2
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (mem_onPlane.mp hw).2
    have h : a = b := by
      have e := congrArg Prod.snd ha
      have f := congrArg Prod.snd hb
      simpa [rat,he] using e.trans ((congrArg (Int.cast : ℤ → ℚ) he).trans f.symm)
    exact rat_inj (ha.symm.trans (h ▸ hb))
  · rw [dim_plane,sq]
    apply le_trans (Finset.card_le_card (Finset.filter_subset _ (square k)))
    rw [square,Finset.card_product]
    exact Nat.mul_le_mul (card_axis _) (card_axis _)

def alphabet (k : ℕ) : Kind → Finset (ℤ × ℤ)
  | none => square k
  | some _ => (axis k) ×ˢ {0}

theorem alphabet_sub (k : ℕ) (ν : Kind) : alphabet k ν ⊆ square k := by
  cases ν
  · exact Finset.Subset.refl _
  · intro v hv
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hv
    exact Finset.mem_product.mpr ⟨h₁,Finset.mem_singleton.mp h₂ ▸ zero_axis k⟩

variable {l : Counts} {k : ℕ}

def tests (l : Counts) (k : ℕ) : Finset (Coeff l) :=
  (Fintype.piFinset fun i : Slot l => alphabet k i.1).erase 0

theorem mem_tests {w : Coeff l} :
    w ∈ tests l k ↔ w ≠ 0 ∧ ∀ i, w i ∈ alphabet k i.1 := by
  rw [tests,Finset.mem_erase,Fintype.mem_piFinset]

def active (w : Coeff l) : Finset Block :=
  Finset.univ.filter fun S => ∃ j, (w ⟨some S,j⟩).1 ≠ 0

def spanPairs (w : Coeff l) : Plane :=
  Submodule.span ℚ (Set.range fun j => rat (w ⟨none,j⟩))

def groupOf (w : Coeff l) := (active w,spanPairs w)

def groups (k : ℕ) : Finset (Finset Block × Plane) := by
  classical
  exact Finset.univ ×ˢ ((square k).powerset.image fun (s : Finset (ℤ × ℤ)) => Submodule.span ℚ (rat '' (s : Set _)))

theorem mem_groups {w : Coeff l} (h : w ∈ tests l k) : groupOf w ∈ groups k := by
  classical
  let s := Finset.univ.image fun j => w ⟨none,j⟩
  have hs : s ⊆ square k := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact (mem_tests.mp h).2 ⟨none,j⟩
  refine Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr
    ⟨s,Finset.mem_powerset.mpr hs,?_⟩⟩
  change _ = spanPairs w
  rw [spanPairs,← Function.comp_def,Set.range_comp]
  simp [s]

end ThreeSensors.Offsets
