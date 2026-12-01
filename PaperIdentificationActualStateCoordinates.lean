import PaperIdentificationActualLeadingState
import PaperIdentificationStateCoordinates
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology BigOperators ContDiff
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialShooting RadialPower.Matching
open RadialPower.ProjectionCell
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_matching_coordinate_errors {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0<γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    (e:Fin Q.atoms.points.card≃{a // a∈Q.atoms.points})
    {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ∃C>0,∀ᶠn in atTop,∀i:Fin Q.atoms.points.card,
      |Real.log (1/peakScale Z (ξ (e i)) n)-p n*concentrationRate (q n/p n)-radialLambda (q n/p n)-
        2*Real.pi*configurationPhi (Perron.robinValue D hg) (Perron.green D hg) (fun j=>ξ (e j) n) i|≤C/p n ∧
      |peakNormalizedU Z (ξ (e i)) n 0-massRatioParameter globalSolution (q n/p n)-radialT (q n/p n)/p n|
        ≤C/(p n)^2 := by
  obtain ⟨C,hC,hbound⟩:=Q.actual_matching_first_order hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax e hr hrρ
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound] with n hn
  exact matching_state_coordinate_errors (zero_lt_one.trans (hp n)) (Perron.robinValue D hg)
    (Perron.green D hg) (fun i=>ξ (e i) n)
    (fun i=>Real.log (1/peakScale Z (ξ (e i)) n)) (fun i=>peakNormalizedU Z (ξ (e i)) n 0) hn

end PlanarArxiv.Multicore
