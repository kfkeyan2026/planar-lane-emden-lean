import PaperIdentificationPhysicalTestEstimate
import PaperIdentificationKernelCoreTests
import PaperIdentificationActualCoreEnvelope

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

/-- The true off-diagonal Green interaction of each physical core equals its actual
source mass times G at the center, to O(delta^gamma). The G bounds and
source majorants are derived from the original domain and entry data. -/
theorem MulticoreEntry.actual_green_interaction_core_moments {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q:ℕ→ℝ} {Z:∀n,Solution D (p n) (q n)}
    {F:Finset (closure D.region)} {ξ:closure D.region→ℕ→Plane} {ρ k₀ k₁ m γ:ℝ}
    (H:MulticoreEntry D hg p q Z F ξ ρ k₀ k₁)
    (hp:∀n,0<p n) (hq:∀n,0<q n) (hγ:0≤γ) (hγ1:γ≤1) (hm:2 < m-γ)
    (hmass:∀t∈Icc k₀ k₁,m<2*(1+t) ∧ m<2*(1+t⁻¹))
    {a:closure D.region} (ha:a∈F) (hρ:0<ρ)
    (hball:closedBall (a:Plane) (8*ρ)⊆D.region) {r:ℝ} (hr:0<r) (hrρ:2*r≤ρ)
    {T:Set Plane} (hT:IsCompact T) (hTD:T⊆D.region)
    (hsep:∀x∈T,∀y∈closedBall (a:Plane) (3*ρ),x≠y) :
    ∃C>0,∀ᶠn in atTop,∀x∈T,
      |(q n/peakA Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),Perron.green D hg x z*((Z n).v z)^(p n))-
        Perron.green D hg x (ξ a n)*((q n/peakA Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),((Z n).v z)^(p n)))|≤
          C*(peakScale Z (ξ a) n)^γ ∧
      |(p n/peakB Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),Perron.green D hg x z*((Z n).u z)^(q n))-
        Perron.green D hg x (ξ a n)*((p n/peakB Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),((Z n).u z)^(q n)))|≤
          C*(peakScale Z (ξ a) n)^γ := by
  obtain ⟨K,hK,htest⟩:=physical_core_test_estimate hγ hγ1 hm
  obtain ⟨B,hB,hkern⟩:=green_moving_core_tests D hg hρ
    ((closedBall_subset_closedBall (by linarith : 3*ρ≤8*ρ)).trans hball) hT hTD hsep
  obtain ⟨M,hM,hsource⟩:=H.actual_core_source_bounds hp hq (by linarith) hmass ha hρ hball hrρ
  refine ⟨K*M*B,by positivity,?_⟩
  filter_upwards [hsource,H.normalization a ha,(H.centers a ha).eventually (ball_mem_nhds _ hρ)]
    with n hn hN hξ x hx
  have hlocal:ball (ξ a n) (2*r)⊆D.region:=by
    intro z hz
    apply hball
    have ht:=dist_triangle z (ξ a n) (a:Plane)
    have h1:=mem_ball.mp hz
    have h2:=mem_ball.mp hξ
    exact mem_closedBall.mpr (by linarith)
  have hk:=hkern x hx (ξ a n) (ball_subset_closedBall hξ) (2*r) (by positivity) hrρ
  constructor
  · exact htest (p n) (q n) (peakScale Z (ξ a) n) (peakA Z (ξ a) n) (peakB Z (ξ a) n)
      (2*r) M B (hp n) hN.2.2.1 hN.1 hN.2.1 (by positivity) hM.le hB.le hN.2.2.2.1
      (Z n).v (ξ a n) (fun z hz=>((Z n).positive_v z (hlocal hz)).le)
      hn.1 (fun y=>(hn.2.2 y).1) _ hk.1 hk.2.1 hk.2.2
  · exact htest (q n) (p n) (peakScale Z (ξ a) n) (peakB Z (ξ a) n) (peakA Z (ξ a) n)
      (2*r) M B (hq n) hN.2.2.1 hN.2.1 hN.1 (by positivity) hM.le hB.le hN.2.2.2.2.1
      (Z n).u (ξ a n) (fun z hz=>((Z n).positive_u z (hlocal hz)).le)
      hn.2.1 (fun y=>(hn.2.2 y).2) _ hk.1 hk.2.1 hk.2.2

end PlanarArxiv.Multicore
