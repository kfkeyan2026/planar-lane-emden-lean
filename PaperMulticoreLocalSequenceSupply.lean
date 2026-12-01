import PaperMulticoreJointSubsequence
import PaperMulticorePohozaevTightness
import PaperMulticoreExtendedTightness
import PaperMulticoreBoundaryAverages
import NecessaryOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration RadialPower.LocalDefects
local notation "Plane" => PlanarPDE.Plane

/-- The local-sequence structure uses the given solutions, actual peak
normalizations and exactly the chosen common index map. -/
def JointPeakLimit.toLocalSequence {D : Domain}
    {hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ → ℝ} {hp : ∀ n,0<p n} {hq : ∀ n,0<q n}
    {Z : ∀ n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ → Plane} {k₀ k₁ : ℝ}
    (J : JointPeakLimit D hg p q hp hq Z A ξ k₀ k₁)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    {r : ℝ} (hr : 0<r)
    (hBp : ∀ n,0<peakB Z ξ n)
    (hscale : ∀ n,0<peakA Z ξ n ∧ 0<peakScale Z ξ n ∧
      (peakScale Z ξ n)^2*q n*(peakB Z ξ n)^(p n)/peakA Z ξ n=1 ∧
      (peakScale Z ξ n)^2*p n*(peakA Z ξ n)^(q n)/peakB Z ξ n=1)
    (hδ : Tendsto (peakScale Z ξ) atTop (𝓝 0))
    (hdom : ∀ n,closedBall (ξ (J.j n)) (2*r)⊆D.region) : PositiveLocalSequence D where
  p := p∘J.j
  q := q∘J.j
  δ := peakScale Z ξ∘J.j
  A := peakA Z ξ∘J.j
  B := peakB Z ξ∘J.j
  ξ := ξ∘J.j
  ρ := r
  p_pos := fun n=>hp (J.j n)
  q_pos := fun n=>hq (J.j n)
  δ_pos := fun n=>(hscale (J.j n)).2.1
  A_pos := fun n=>(hscale (J.j n)).1
  B_pos := fun n=>hBp (J.j n)
  ρ_pos := hr
  solution := fun n=>Z (J.j n)
  interior := hdom
  balance_u := fun n=>(hscale (J.j n)).2.2.1
  balance_v := fun n=>(hscale (J.j n)).2.2.2
  p_tendsto := hpt.comp J.strictMono.tendsto_atTop
  q_tendsto := hqt.comp J.strictMono.tendsto_atTop
  δ_tendsto := hδ.comp J.strictMono.tendsto_atTop

end PlanarArxiv.Multicore
