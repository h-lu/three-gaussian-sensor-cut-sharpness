module

public import Solution.LabelEntropy
public import Solution.RationalChange

/-! Sequences of finite perturbations with labels on a common probability
space. Independent products and deterministic images use the same scale. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open Module
namespace ThreeSensors.Asymp

structure Series (s : World) (E : Type) [AddCommGroup E] [Module ℝ E] where
  sample : Sample s
  X : ∀ i, sample.I i → E
  ctrl : s.Controlled X
  lab : Label sample

namespace Series
variable {s : World} {E F G : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

def draw (X : Series s E) (i : Stage) (ω : s.Ω) : FD.Draw E :=
  ⟨X.sample.I i,X.X i,X.lab.rel i ω⟩

def value (X : Series s E) := Label.ker X.X
def ent (X : Series s E) := X.value.h X.lab

def map (X : Series s E) (f : E →ₗ[ℝ] F) : Series s F where
  sample := X.sample
  X i a := f (X.X i a)
  ctrl := X.ctrl.map f
  lab := X.lab

def prod (X : Series s E) (Y : Series s F) : Series s (E × F) where
  sample := X.sample.prod Y.sample
  X i w := (X.X i w.1,Y.X i w.2)
  ctrl := X.ctrl.prod Y.ctrl
  lab := X.lab.prod Y.lab

def tagged (X : Series s E) (L : Label X.sample) : Series s E := { X with lab := L }

def given (X : Series s E) (f : E →ₗ[ℝ] F) :=
  X.tagged ((X.map f).value ⊓ X.lab)

def plus (X Y : Series s E) :=
  (X.prod Y).map (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E)

def neg (X : Series s E) := X.map (-LinearMap.id)
def scale (X : Series s E) (t : ℝ) := X.map (t • LinearMap.id)

def empty (s : World) (E : Type) [AddCommGroup E] [Module ℝ E] : Series s E where
  sample := Sample.cube s 0
  X _ _ := 0
  ctrl := s.controlled_zero _
  lab := ⊤

def cube (s : World) (d : ℕ) : Series s (Coords d) where
  sample := Sample.cube s d
  X := s.point d
  ctrl := s.controlled_point d
  lab := ⊤

def full (s : World) (E : Type) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :=
  (cube s (finrank ℝ E)).map (coordEquiv E).toLinearMap

def grid (s : World) (P : Submodule ℝ E) [FiniteDimensional ℝ P] :=
  (full s P).map P.subtype

variable (X Y Z : Series s E)

theorem val : s.Val (fun i ω => (X.draw i ω).ent) X.ent := X.value.val X.lab

theorem nonneg : 0 ≤ X.ent := Label.nonneg _ _

theorem upper [FiniteDimensional ℝ E] : X.ent ≤ finrank ℝ E :=
  (X.value.h_le_H X.lab).trans (Label.H_controlled X.ctrl)

theorem ent_prod (Y : Series s F) : (X.prod Y).ent = X.ent + Y.ent :=
  (X.prod Y).val.eq (X.val.add Y.val) (fun i ω => (X.draw i ω).ent_prod (Y.draw i ω))

theorem ent_map_le (f : E →ₗ[ℝ] F) : (X.map f).ent ≤ X.ent :=
  (X.map f).val.le X.val (fun i ω => (X.draw i ω).ent_map_le f)

theorem ent_inj {f : E →ₗ[ℝ] F} (hf : Function.Injective f) : (X.map f).ent = X.ent :=
  (X.map f).val.eq X.val (fun i ω => (X.draw i ω).ent_map_of_injective hf)

theorem ent_given (f : E →ₗ[ℝ] F) : (X.given f).ent = X.ent - (X.map f).ent :=
  (X.given f).val.eq (X.val.sub (X.map f).val) (fun i ω => (X.draw i ω).ent_given f)

theorem pair_le (f : E →ₗ[ℝ] F) (g : E →ₗ[ℝ] G) :
    (X.map (f.prod g)).ent ≤ (X.map f).ent + (X.map g).ent :=
  (X.map (f.prod g)).val.le ((X.map f).val.add (X.map g).val)
    (fun i ω => (X.draw i ω).ent_pair_le f g)

theorem map_id : X.map LinearMap.id = X := rfl
theorem map_map (f : E →ₗ[ℝ] F) (g : F →ₗ[ℝ] G) :
    (X.map f).map g = X.map (g.comp f) := rfl

theorem map_plus (f : E →ₗ[ℝ] F) :
    (X.plus Y).map f = (X.map f).plus (Y.map f) := by
  unfold plus map prod
  dsimp only [LinearMap.add_apply,LinearMap.fst_apply,LinearMap.snd_apply]
  simp only [map_add]

@[simp] theorem ent_cube (s : World) (d : ℕ) : (cube s d).ent = d := by
  have he : (cube s d).value = ⊥ := Label.ker_inj (s.point_injective d)
  rw [ent,he]
  exact Label.H_cube s d

@[simp] theorem ent_full (s : World) (E : Type) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] : (full s E).ent = finrank ℝ E :=
  ((cube s _).ent_inj (f := (coordEquiv E).toLinearMap) (coordEquiv E).injective).trans
    (ent_cube s _)

@[simp] theorem ent_grid (s : World) (P : Submodule ℝ E) [FiniteDimensional ℝ P] :
    (grid s P).ent = finrank ℝ P :=
  ((full s _).ent_inj P.injective_subtype).trans (ent_full s _)

theorem ent_empty (s : World) (E : Type) [AddCommGroup E] [Module ℝ E] :
    (empty s E).ent = 0 := Label.h_zero (P := (empty s E).value) (L := (empty s E).lab)
      (fun _ _ _ _ _ => rfl)

theorem map_zero (F : Type) [AddCommGroup F] [Module ℝ F] :
    (X.map (0 : E →ₗ[ℝ] F)).ent = 0 :=
  Label.h_zero (P := (X.map (0 : E →ₗ[ℝ] F)).value) (L := X.lab) (fun _ _ _ _ _ => rfl)

end Series
end ThreeSensors.Asymp
