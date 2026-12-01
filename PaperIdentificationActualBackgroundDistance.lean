import PaperIdentificationEnumeratedBounds
import PaperIdentificationBackgroundState

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower RadialPower.Matching
open PlanarArxiv.Construction
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_background_state_distance {D:Domain}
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
    {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ)
    {ρb Hb Cg Cr:ℝ} {K:Set (Fin Q.atoms.points.card→Plane)}
    (hK:IsCompact K) (hinside:∀x∈K,∀i,x i∈D.region) (hinj:∀x∈K,Function.Injective x)
    (d:ℕ→ActualLinearBackground D.isOpen (D.compact.isBounded.subset subset_closure) hg
      k₀ k₁ ρb Hb Cg Cr m K)
    (hdata:∀ᶠn in atTop,(d n).p=p n ∧ (d n).κ=q n/p n ∧ (d n).ξ=fun i=>ξ (e i) n) :
    ExpSmall p (fun n=>‖(fun i=>actualMatchingState Z (ξ (e i)) n)-(d n).z‖) := by
  have hh:=Q.enumerated_matching_bounds hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax e hr hrρ
  exact given_background_matching_distance D hg hJ hk₀ ((hratio 0).1.trans (hratio 0).2)
    hK hinside hinj hpt hratio (fun n i=>ξ (e i) n) d hdata
    (fun n i=>actualMatchingState Z (ξ (e i)) n) hh.1 hh.2

end PlanarArxiv.Multicore
