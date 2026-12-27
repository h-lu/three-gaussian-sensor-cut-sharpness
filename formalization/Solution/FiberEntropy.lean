module

public import Solution.Average

/-! Conditional Shannon entropy of finite uniform draws. A setoid records
only which values agree and allows arbitrary alphabets for observations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace ThreeSensors.FD

variable {I : Type} [Fintype I] (P Q L : Setoid I)

open Classical in
def cell (i : I) := Finset.univ.filter (fun j => P i j)

theorem mem_cell {i j : I} : j ∈ cell P i ↔ P i j := by
  classical
  simp [cell]

@[simp] theorem self_cell (i : I) : i ∈ cell P i := (mem_cell _).mpr (P.refl' i)

theorem cell_eq {i j : I} (h : P i j) : cell P i = cell P j := by
  ext k
  rw [mem_cell,mem_cell]
  exact ⟨P.trans' (P.symm' h),P.trans' h⟩

theorem cell_le {P Q : Setoid I} (hle : P ≤ Q) (i : I) : cell P i ⊆ cell Q i :=
  fun _ hj => (mem_cell _).mpr (hle ((mem_cell _).mp hj))

def size (i : I) : ℝ := (cell P i).card

theorem size_eq {i j : I} (h : P i j) : size P i = size P j := by
  unfold size
  rw [cell_eq P h]

theorem one_le_size (i : I) : 1 ≤ size P i := by
  unfold size
  exact_mod_cast (Finset.card_pos.mpr ⟨i,self_cell P i⟩)

theorem size_pos (i : I) : 0 < size P i := zero_lt_one.trans_le (one_le_size P i)

theorem size_mono {P Q : Setoid I} (h : P ≤ Q) (i : I) : size P i ≤ size Q i :=
  Nat.cast_le.mpr (Finset.card_le_card (cell_le h i))

theorem size_le (i : I) : size P i ≤ Fintype.card I := Nat.cast_le.mpr (Finset.card_le_univ _)

@[simp] theorem size_top (i : I) : size ⊤ i = (Fintype.card I : ℝ) := by
  simp [size,cell,Setoid.top_def]

@[simp] theorem size_bot (i : I) : size ⊥ i = 1 := by
  rw [size,show cell ⊥ i = {i} from Finset.ext (fun _ => (mem_cell _).trans
    (eq_comm.trans Finset.mem_singleton.symm)),Finset.card_singleton,Nat.cast_one]

def H := log (Fintype.card I) - avg (fun i => log (size P i))

def h := H (P ⊓ L) - H L

def info (i : I) := log (size L i) - log (size (P ⊓ L) i)

theorem h_eq : h P L = avg (info P L) := by
  unfold info
  rw [h,H,H,avg_sub]
  ring

theorem H_anti {P Q : Setoid I} (h : P ≤ Q) : H Q ≤ H P :=
  sub_le_sub_left (avg_mono (fun i => log_le_log (size_pos P i) (size_mono h i))) _

theorem H_le : H P ≤ log (Fintype.card I) :=
  sub_le_self _ (avg_nonneg fun i => log_nonneg (one_le_size P i))

@[simp] theorem H_bot : H (⊥ : Setoid I) = log (Fintype.card I) := by simp [H,avg]

@[simp] theorem H_top [Nonempty I] : H (⊤ : Setoid I) = 0 := by simp [H]

theorem H_nonneg [Nonempty I] : 0 ≤ H P := H_top.symm.trans_le (H_anti le_top)

theorem h_nonneg : 0 ≤ h P L := sub_nonneg.mpr (H_anti inf_le_right)

theorem h_le [Nonempty I] : h P L ≤ log (Fintype.card I) :=
  (sub_le_self (H (P ⊓ L)) (H_nonneg L)).trans (H_le (P ⊓ L))

theorem h_anti {P Q : Setoid I} (he : P ≤ Q) : h Q L ≤ h P L :=
  sub_le_sub_right (H_anti (P := P ⊓ L) (Q := Q ⊓ L) (inf_le_inf_right L he)) (H L)

theorem h_congr {P Q : Setoid I} (he : P ⊓ L = Q ⊓ L) : h P L = h Q L := by rw [h,h,he]

theorem chain : h (P ⊓ Q) L = h P L + h Q (P ⊓ L) := by
  rw [h,h,h,inf_comm P Q,inf_assoc]
  ring

@[simp] theorem h_top [Nonempty I] : h P ⊤ = H P := by simp [h]
@[simp] theorem top_h : h ⊤ L = 0 := by simp [h]
@[simp] theorem self_h : h P P = 0 := by simp [h]

theorem h_zero {P L : Setoid I} (he : L ≤ P) : h P L = 0 := by
  rw [h,inf_eq_right.mpr he,sub_self]

end ThreeSensors.FD
