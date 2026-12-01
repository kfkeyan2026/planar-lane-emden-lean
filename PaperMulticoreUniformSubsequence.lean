import PaperMulticoreCanonicalUniform
import PaperMulticoreCanonicalIdentification
import PaperMulticoreActualTightLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem uniform_smallness_of_strictMono_further {X : Type*} (f : ℕ→X→ℝ) (S : Set X)
    (h : ∀j:ℕ→ℕ,StrictMono j→∃k:ℕ→ℕ,StrictMono k ∧
      ∀ε>0,∀ᶠn in atTop,∀x∈S,f (j (k n)) x<ε) :
    ∀ε>0,∀ᶠn in atTop,∀x∈S,f n x<ε := by
  intro ε hε
  by_contra hn
  have hf : ∃ᶠn in atTop,¬∀x∈S,f n x<ε := by
    simpa only [Filter.Frequently,not_not] using hn
  obtain ⟨j,hj,hbad⟩ := extraction_of_frequently_atTop hf
  obtain ⟨k,_hk,hgood⟩ := h j hj
  obtain ⟨n,hn⟩ := (hgood ε hε).exists
  exact hbad (k n) hn

/-- All six true jet differences vanish uniformly on each fixed ball
along the already constructed common subsequence. -/
theorem TightPeakLimit.pair_jets {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R) (r : ℝ) :
    ∀ε>0,∀ᶠn in atTop,∀x∈closedBall (0:Plane) r,
      pairJetDistance (peakNormalizedU Z ξ (T.j n)) (peakNormalizedV Z ξ (T.j n)) T.U T.V x<ε := by
  let r' := max r 1
  have hr' : 0<r' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h0u := uniform_norm_difference_of_convergence (T.firstJets r').1
  have h0v := uniform_norm_difference_of_convergence (T.firstJets r').2.1
  have h1u := uniform_norm_difference_of_convergence (T.firstJets r').2.2.1
  have h1v := uniform_norm_difference_of_convergence (T.firstJets r').2.2.2
  have h2u := uniform_norm_difference_of_convergence (T.secondJets r' hr').1
  have h2v := uniform_norm_difference_of_convergence (T.secondJets r' hr').2
  intro ε hε
  have he : 0<ε/6 := by positivity
  filter_upwards [h0u (ε/6) he,h0v (ε/6) he,h1u (ε/6) he,h1v (ε/6) he,
    h2u (ε/6) he,h2v (ε/6) he] with n h0u h0v h1u h1v h2u h2v x hx
  have hx' : x∈closedBall (0:Plane) r' := closedBall_subset_closedBall (le_max_left _ _) hx
  have a := h0u x hx'
  have b := h0v x hx'
  have c := h1u x hx'
  have d := h1v x hx'
  have e := h2u x hx'
  have f := h2v x hx'
  simp only [Real.norm_eq_abs] at a b
  dsimp [pairJetDistance]
  linarith

end PlanarArxiv.Multicore
