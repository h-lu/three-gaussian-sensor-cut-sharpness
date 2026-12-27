module

public import Solution.ReportModulus

/-! A uniform integral scaling of the reports on multiplied samples. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FieldCode.Exact
variable {M : Model} {K : FieldOfData} [FiniteDimensional ℚ K] {l : ℕ} {a : Triple}
  (e : Exact M K l a)

def Denominator (d : ℕ) : Prop :=
  ∀ (i : Sensor) (δ : K) (w : Samples M K l i), Small K δ → (∀ j k, Integral K (w j k)) →
    ∀ t, Whole (d * e.send i (δ • w) t)

theorem denominator : ∃ d : ℕ, 0 < d ∧ e.Denominator d := by
  let P (i : Sensor) (w : Samples M K l i) := ∀ j k, ProductGrid K (w j k)
  have hg (i : Sensor) : Grid (P i) :=
    Grid.pi (V := fun _ : Fin l => Fin (M.m i) → K)
      (P := fun _ v => ∀ k, ProductGrid K (v k)) fun _ =>
      Grid.pi (V := fun _ : Fin (M.m i) => K) (P := fun _ => ProductGrid K) fun _ => product_grid K
  let f (i : Sensor) (t : Fin (e.size i)) := (LinearMap.proj t).comp (e.send i)
  choose d hd he using fun i => (hg i).rows (f i)
  refine ⟨∏ i, d i,Finset.prod_pos fun i _ => hd i,fun i δ w hδ hw t => ?_⟩
  exact (he i t (δ • w) (fun j k => ⟨δ,w j k,hδ,hw j k,rfl⟩)).enlarge
    (Finset.dvd_prod_of_mem d (Finset.mem_univ i))

end ThreeSensors.FieldCode.Exact
