import PaperIdentificationLeadingState
import PaperIdentificationEnumeratedBounds
import PaperIdentificationBackgroundState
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

theorem QuantizedFiniteCores.actual_matching_first_order {D:Domain}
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
    ∃C>0,∀ᶠn in atTop,
      ‖(fun i=>actualMatchingState Z (ξ (e i)) n)-
        leadingConfiguration (q n/p n) (Perron.robinValue D hg) (Perron.green D hg)
          (fun i=>ξ (e i) n)‖≤C/p n := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hh:=Q.enumerated_matching_bounds hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ hγ1 hm hmm hmass hρ hball hsep ξ hmax e hr hrρ
  let a:Fin Q.atoms.points.card→Plane:=fun i=>(e i).val.val
  have ha:a∈admissibleConfigurations Q.atoms.points.card D.region:=by
    refine ⟨fun i=>Q.atoms.inside _ (e i).property,?_⟩
    intro i j hij he
    apply hij
    exact e.injective (Subtype.ext (Subtype.ext he))
  obtain ⟨ε,hε,hεsub⟩:=Metric.mem_nhds_iff.mp ((admissibleConfigurations_isOpen D.isOpen).mem_nhds ha)
  let K:=closedBall a (ε/2)
  have hK:IsCompact K:=isCompact_closedBall _ _
  have hsub:K⊆admissibleConfigurations Q.atoms.points.card D.region:=
    (closedBall_subset_ball (by linarith)).trans hεsub
  have hx:Tendsto (fun n i=>ξ (e i) n) atTop (𝓝 a):=
    tendsto_pi_nhds.mpr (fun i=>H.centers (e i) (e i).property)
  have hxK:∀ᶠn in atTop,(fun i=>ξ (e i) n)∈K:=
    (hx.eventually (ball_mem_nhds _ (by positivity : 0<ε/2))).mono (fun _ hn=>ball_subset_closedBall hn)
  have hR:∀x∈K,∀i,ContDiffAt ℝ 1 (Perron.robinValue D hg) (x i):=by
    intro x hx i
    exact ((Perron.robinValue_C2 D hg).contDiffAt (D.isOpen.mem_nhds ((hsub hx).1 i))).of_le (by norm_num)
  have hG:∀x∈K,∀i j,i≠j → ContDiffAt ℝ 1
      (fun y:Plane×Plane=>Perron.green D hg y.1 y.2) (x i,x j):=by
    intro x hx i j hij
    exact Perron.green_C1 D hg ((hsub hx).1 i) ((hsub hx).1 j) ((hsub hx).2 i j hij)
  exact matching_state_first_order hJ hk₀ ((hratio 0).1.trans (hratio 0).2) hK hR hG hpt
    (Eventually.of_forall hratio) (fun n i=>ξ (e i) n) hxK
    (fun n i=>actualMatchingState Z (ξ (e i)) n) hh.1 hh.2

end PlanarArxiv.Multicore
