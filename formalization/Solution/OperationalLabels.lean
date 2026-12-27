module

public import Solution.LabelBundle
public import Solution.Cross
public import Solution.Cuts
public import Solution.IntegralCharge

/-! Local and joint labels for a single sequence of genuine policies.
All word evaluations keep the same common center and seeds. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Real
open scoped Topology
namespace ThreeSensors.Asymp

def Tiny {E : Type} [NormedAddCommGroup E] {I : Stage → Type} (x : ∀ i, I i → E) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in along, ∀ t, ‖x i t‖ ≤ δ

section
variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] {I J : Stage → Type}
  {x y : ∀ i, I i → E}

theorem Scale.Controlled.small {s : Scale} [NormedSpace ℝ E] (hx : s.Controlled x) :
    Tiny x := fun _ he => hx.tiny he

theorem Tiny.pull (hx : Tiny x) (p : ∀ i, J i → I i) :
    Tiny (fun i t => x i (p i t)) := fun _ he => (hx _ he).mono (fun i hi t => hi (p i t))

theorem Tiny.add (hx : Tiny x) (hy : Tiny y) : Tiny (fun i t => x i t + y i t) := by
  intro δ hδ
  filter_upwards [hx _ (half_pos hδ),hy _ (half_pos hδ)] with i h₁ h₂ t
  exact (norm_add_le_of_le (h₁ t) (h₂ t)).trans_eq (add_halves _)

theorem Tiny.map [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E]
    (hx : Tiny x) (f : E →ₗ[ℝ] F) : Tiny (fun i t => f (x i t)) := by
  obtain ⟨K,hK,h⟩ := upper_linear f
  intro δ hδ
  filter_upwards [hx _ (div_pos hδ hK)] with i hi t
  exact (h _).trans ((le_div_iff₀' hK).mp (hi t))

theorem Tiny.shift {w : Stage → E} (hx : Tiny x) (hw : Tendsto w along (𝓝 0)) :
    Tiny (fun i t => x i t + w i) :=
  hx.add (y := fun i _ => w i) fun δ hδ => (hw.norm.eventually_le_const
    (by rwa [norm_zero])).mono (fun _ hi _ => hi)

end

structure Setting (M : Model) (a : Triple) extends Process M a where
  valid : M.Valid
  minimal : a ∈ M.minimal

namespace Setting
variable {M : Model} {a : Triple} (P : Setting M a)

theorem of_mem (h : M.Valid) (ha : a ∈ M.sequential M.MSE ∩ M.minimal) :
    Nonempty (Setting M a) := by
  obtain ⟨p⟩ := process ha.1
  exact ⟨p,h,ha.2⟩

abbrev W := P.toProcess.world P.valid

include P in
theorem cover (j : Sensor) : ∃ S, j ∈ S ∧ M.tight a S :=
  (Model.minimal_iff P.minimal.1).mp P.minimal j

def send (j : Sensor) (i : Stage) (x : Vec (M.m j)) (ω : M.Trial) : Word :=
  (P.c i).send j (M.reading j ω.1 + x,ω.2.1 j)

theorem send_measurable (j : Sensor) (i : Stage) (x : Vec (M.m j)) :
    Measurable (P.send j i x) :=
  ((P.c i).send_measurable j).comp
    ((((M.measurable_reading j).comp measurable_fst).add measurable_const).prodMk
      measurable_snd.fst.eval)

theorem send_eq (j : Sensor) (i : Stage) (x : M.X) (ω : M.Trial) :
    P.send j i (M.reading j x) ω = M.messages (P.c i) (M.move x ω) j := by
  simp only [send,Model.messages,Model.move,map_add]

variable {U : Sample P.W}

def localLabel (j : Sensor) (v : ∀ i, U.I i → Vec (M.m j)) : Label U :=
  Label.obs (fun i t => P.send j i (v i t)) (fun i _ => P.send_measurable j i _)

def word (x : ∀ i, U.I i → M.X) (j : Sensor) : Label U :=
  P.localLabel j (fun i t => M.reading j (x i t))

def words (x : ∀ i, U.I i → M.X) (S : Finset Sensor) : Label U :=
  Label.bundle (P.word x) S

theorem word_rel (x : ∀ i, U.I i → M.X) (j : Sensor) (i : Stage) (ω : M.Trial) (u v : U.I i) :
    (P.word x j).rel i ω u v ↔
      M.messages (P.c i) (M.move (x i u) ω) j = M.messages (P.c i) (M.move (x i v) ω) j := by
  rw [← send_eq,← send_eq]
  rfl

theorem words_rel (x : ∀ i, U.I i → M.X) (S : Finset Sensor) (i : Stage) (ω : M.Trial)
    (u v : U.I i) :
    (P.words x S).rel i ω u v ↔ ∀ j ∈ S,
    M.messages (P.c i) (M.move (x i u) ω) j = M.messages (P.c i) (M.move (x i v) ω) j := by
  exact (Label.bundle_rel (P.word x) S i ω u v).trans (forall_congr' fun j =>
    forall_congr' fun _ => P.word_rel x j i ω u v)

theorem words_all (x : ∀ i, U.I i → M.X) (i : Stage) (ω : M.Trial) (u v : U.I i) :
    (P.words x Finset.univ).rel i ω u v ↔
    M.messages (P.c i) (M.move (x i u) ω) = M.messages (P.c i) (M.move (x i v) ω) := by
  rw [words_rel,funext_iff]
  simp

theorem words_compl (x : ∀ i, U.I i → M.X) (S : Finset Sensor) :
    P.words x Finset.univ = P.words x S ⊓ P.words x Sᶜ := Label.bundle_compl _ _

theorem word_of_equal (x : ∀ i, U.I i → M.X) (j : Sensor) :
    Label.ker (fun i t => M.reading j (x i t)) ≤ P.word x j :=
  fun i ω _ _ h => congrArg (fun v => P.send j i v ω) h

end Setting
end ThreeSensors.Asymp
