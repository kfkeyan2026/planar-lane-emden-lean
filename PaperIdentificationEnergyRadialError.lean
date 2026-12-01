import PaperIdentificationActualRadialError
import PaperFiniteCoresData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

/-- The original finite-energy core extraction supplies the true total
source budget. No forcing, radial-approximation or source-moment estimate
is an additional premise of this actual error estimate. -/
theorem QuantizedFiniteCores.centered_radial_error {D:Domain}
    {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    (hconn:IsPreconnected D.region) {p q:ℕ→ℝ}
    {hp₀:∀n,0<p n} {hq₀:∀n,0<q n} {Z:∀n,Solution D (p n) (q n)}
    {ρ k₀ k₁ κ m m₀ l u γ:ℝ}
    (Q:QuantizedFiniteCores D hg p q hp₀ hq₀ Z k₀ k₁)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (hk₀:0<k₀) (hratio:∀n,q n/p n∈Icc k₀ k₁)
    (hκ:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hγ:0≤γ) (hγ1:γ≤1) (hm:2 < m-γ) (hmm:m < m₀)
    (hmass:∀t∈Icc k₀ k₁,m₀<2*(1+t) ∧ m₀<2*(1+t⁻¹))
    (hρ:0<ρ) (hball:∀a∈Q.atoms.points,closedBall (a:Plane) (8*ρ)⊆D.region)
    (hsep:∀a∈Q.atoms.points,∀b∈Q.atoms.points,b≠a→
      Disjoint (closedBall (a:Plane) (8*ρ)) (closedBall (b:Plane) (8*ρ)))
    (ξ:closure D.region→ℕ→Plane)
    (hmax:∀a∈Q.atoms.points,∀n,ξ a n∈closedBall (a:Plane) (4*ρ) ∧
      IsMaxOn (Z n).v (closedBall (a:Plane) (4*ρ)) (ξ a n))
    {a:closure D.region} (ha:a∈Q.atoms.points) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ∃B>0,∃E>0,∀ᶠn in atTop,∃h₁ h₂:Plane→ℝ,
      CenteredPhysicalError (peakScale Z (ξ a) n) B h₁ ∧
      CenteredPhysicalError (peakScale Z (ξ a) n) B h₂ ∧
      ∀y∈ball (0:Plane) (2*r/peakScale Z (ξ a) n),
        |peakNormalizedU Z (ξ a) n y-(sameCenterRadial Z (ξ a) hp hq n).u ‖y‖-h₁ y|+
        |peakNormalizedV Z (ξ a) n y-(sameCenterRadial Z (ξ a) hp hq n).v ‖y‖-h₂ y|≤
          E*(peakScale Z (ξ a) n)^γ*ell y := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hb4:closedBall (a:Plane) (4*ρ)⊆D.region:=
    (closedBall_subset_closedBall (by linarith : 4*ρ≤8*ρ)).trans (hball a ha)
  have hsep4:∀b∈Q.atoms.points,b≠a→4*ρ<dist b a := by
    intro b hb hne
    by_contra hn
    have hd:dist (b:Plane) (a:Plane)≤4*ρ:=le_of_not_gt hn
    exact Set.disjoint_left.mp (hsep a ha b hb hne)
      (mem_closedBall.mpr (hd.trans (by linarith : 4*ρ≤8*ρ)))
      (mem_closedBall_self (by positivity))
  have hbudget:=actual_normalized_total_source_budget D hg hconn p q hp₀ hq₀ hpt hqt Z
    hk₀ hratio Q.atoms ha (by positivity : 0<4*ρ) hb4 hsep4 (ξ a)
    (fun n=>(hmax a ha n).1) (fun n=>(hmax a ha n).2)
  exact H.actual_centered_radial_error hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1 hm hmm hmass
    ha hρ (hball a ha) hr hrρ hbudget

end PlanarArxiv.Multicore
