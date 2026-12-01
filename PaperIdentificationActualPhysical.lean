import PaperIdentificationNormalizedCutoff
import PaperIdentificationActualTail

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.GreenOperator RadialPower
local notation "Plane" => PlanarPDE.Plane

structure CenteredPhysicalError (δ C:ℝ) (h:Plane→ℝ) : Prop where
  continuous : Continuous h
  zero : h 0=0
  differentiable : DifferentiableAt ℝ h 0
  bound : ∀y,|h y|≤C*min (δ*‖y‖) 1
  derivative_bound : ‖fderiv ℝ h 0‖≤C*δ

/-- Both physical errors are produced from the actual Green solution.
The sole mass input is the genuine normalized total-source budget, already
provided by energy concentration; neither error nor a matching estimate
is assumed. -/
theorem MulticoreEntry.actual_physical_errors {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n)
    {a:closure D.region} (ha:a∈F) (hρ:0<ρ)
    (hball:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ)
    (hbudget:∃M>0,∀ᶠn in atTop,
      (q n/peakA Z (ξ a) n)*(∫z in D.region,((Z n).v z)^(p n))≤M ∧
      (p n/peakB Z (ξ a) n)*(∫z in D.region,((Z n).u z)^(q n))≤M) :
    ∃C>0,∀ᶠn in atTop,∃h₁ h₂:Plane→ℝ,
      CenteredPhysicalError (peakScale Z (ξ a) n) C h₁ ∧
      CenteredPhysicalError (peakScale Z (ξ a) n) C h₂ ∧
      (∀y,‖y‖≤2*r/peakScale Z (ξ a) n→
        peakNormalizedU Z (ξ a) n y-peakNormalizedU Z (ξ a) n 0=
        bridgePotential ((ball (0:Plane) (4*r/peakScale Z (ξ a) n)).indicator
          (fun z=>powerSource (p n) (peakNormalizedV Z (ξ a) n z))) y+h₁ y) ∧
      (∀y,‖y‖≤2*r/peakScale Z (ξ a) n→
        peakNormalizedV Z (ξ a) n y-peakNormalizedV Z (ξ a) n 0=
        bridgePotential ((ball (0:Plane) (4*r/peakScale Z (ξ a) n)).indicator
          (fun z=>powerSource (q n) (peakNormalizedU Z (ξ a) n z))) y+h₂ y) := by
  have hb4:closedBall (a:Plane) (4*ρ)⊆D.region:=
    (closedBall_subset_closedBall (by linarith : 4*ρ≤8*ρ)).trans hball
  obtain ⟨K,hK,hcut⟩:=normalized_actual_green_cutoff D hg hρ hr hrρ hb4
  obtain ⟨M,hM,hb⟩:=hbudget
  refine ⟨K*M,by positivity,?_⟩
  filter_upwards [H.normalization a ha,hb,(H.centers a ha).eventually (ball_mem_nhds (a:Plane) hρ)] with n hN hb hc
  have hp0:0<p n:=by linarith [hp n]
  have hq0:0<q n:=by linarith [hq n]
  have hδ:=hN.2.2.1
  have hgreen:=solution_green_identity D hg hp0 hq0 (Z n)
  obtain ⟨h₁,h₁c,h₁0,h₁d,h₁eq,h₁b,h₁der⟩:=hcut (ξ a n) hc
    (p n) (q n) (peakScale Z (ξ a) n) (peakA Z (ξ a) n) (peakB Z (ξ a) n) M
    hp0 hq0 hδ hN.1 hN.2.1 hM.le hN.2.2.2.1
    (Z n).v (Z n).u (Z n).continuous_v (fun z hz=>((Z n).positive_v z hz).le)
    hgreen.1 hb.1
  obtain ⟨h₂,h₂c,h₂0,h₂d,h₂eq,h₂b,h₂der⟩:=hcut (ξ a n) hc
    (q n) (p n) (peakScale Z (ξ a) n) (peakB Z (ξ a) n) (peakA Z (ξ a) n) M
    hq0 hp0 hδ hN.2.1 hN.1 hM.le hN.2.2.2.2.1
    (Z n).u (Z n).v (Z n).continuous_u (fun z hz=>((Z n).positive_u z hz).le)
    hgreen.2 hb.2
  refine ⟨h₁,h₂,⟨h₁c,h₁0,h₁d,h₁b,h₁der⟩,⟨h₂c,h₂0,h₂d,h₂b,h₂der⟩,?_,?_⟩
  · intro y hy
    simpa only [peakNormalizedU,peakNormalizedV,smul_zero,add_zero] using h₁eq y hy
  · intro y hy
    simpa only [peakNormalizedU,peakNormalizedV,smul_zero,add_zero] using h₂eq y hy

end PlanarArxiv.Multicore
