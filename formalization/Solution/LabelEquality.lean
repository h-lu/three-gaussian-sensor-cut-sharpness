module

public import Solution.SampleDigits

/-! Equality of the local finite labels implies both the raw and
the encoded divisibility statements used in the refinement. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ThreeSensors.FieldCode.Exact
variable {M : Model} {K : FieldOfData} [FiniteDimensional ℚ K] {l m p d : ℕ}
  {a : Triple} (e : Exact M K l a) {s : Fin l → ℝ} {δ : K}
  {hp : 0 < p} {hm : 0 < m} {x y : M.X}

def Same (hp : 0 < p) (hm : 0 < m) (d : ℕ) (δ : K) (s : Fin l → ℝ) (x y : M.X) : Prop :=
  ∀ i, e.label hp hm d δ i (stack K s x i) = e.label hp hm d δ i (stack K s y i)

theorem same_raw (h : e.Same hp hm d δ s x y) (j : Fin l) :
    ∃ z, IntegralData z ∧ layer (stack K s x - stack K s y) j = (p : ℚ) • z := by
  have hh (i : Sensor) (k : Fin (M.m i)) :=
    raw_residue (K := K) (hm := hp)
      (show Integral K (stack K s x i j k) from rounded_integral K _)
      (show Integral K (stack K s y i j k) from rounded_integral K _)
      (fun t => congrFun (congrFun (congrFun (congrArg Prod.fst (h i)) j) k) t)
  choose z hz he using hh
  exact ⟨z,hz,funext fun i => funext (he i)⟩

theorem same_reports (hd : e.Denominator d) (hδ : Small K δ) (h : e.Same hp hm d δ s x y) :
    e.Congruent d m (δ • (stack K s x - stack K s y)) := by
  have hv (v : M.X) (i : Sensor) :=
    hd i δ (stack K s v i) hδ (fun _ _ => rounded_integral K _)
  have hh (i : Sensor) (t : Fin (e.size i)) :=
    residue_sub (hm := hm) (hv x i t) (hv y i t)
      (congrFun (congrArg Prod.snd (h i)) t)
  choose z hz he using hh
  refine ⟨z,hz,?_⟩
  rw [smul_sub,map_sub,smul_sub]
  exact funext fun i => funext (he i)

theorem packets {p : ℕ} (hp : 0 < p) (g n d : ℕ) (δ : K) (s : Fin l → ℝ) :
    ∃ L : M.Codes,
      (∀ x y, M.report L x = M.report L y → e.Same hp (by positivity : 0 < 2^(g+n)) d δ s x y) ∧
      ∀ i u, ((L i).send u).length =
        1 + (p * Module.finrank ℚ K * M.m i * l + (g+n)*e.size i) := by
  let m := 2^(g+n)
  have hm : 0 < m := by unfold m; positivity
  let w (i : Sensor) := p * Module.finrank ℚ K * M.m i * l + (g+n)*e.size i
  let f (i : Sensor) := e.label hp hm d δ i ∘ sample M K s i
  have h (i : Sensor) := LocalCode.packet (fun _ : Vec (M.m i) => 0) (f i)
    measurable_const (e.measurable_label hp hm d δ s i) (fun _ => Finset.univ)
    (fun _ => w i) (fun _ => Finset.mem_univ _) (fun _ => by
      rw [Finset.card_univ]
      exact e.card_labels p g n i)
  choose L hl he using h
  exact ⟨L,fun x y hx i => (he i _ _ (congrFun hx i)).2,hl⟩

end ThreeSensors.FieldCode.Exact
