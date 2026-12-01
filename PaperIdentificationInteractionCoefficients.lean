import PaperIdentificationPhysicalMasses
import PaperIdentificationActualRegularMoments
import PaperIdentificationActualInteractionMoments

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

theorem QuantizedFiniteCores.actual_interaction_coefficient_moments {D:Domain}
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
    {a:closure D.region} (ha:a∈Q.atoms.points) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ)
    {T:Set Plane} (hT:IsCompact T) (hTD:T⊆D.region)
    (hobs:∀x∈T,∀y∈closedBall (a:Plane) (3*ρ),x≠y) :
    ∃C>0,∀ᶠn in atTop,∀x∈T,
      |(q n/peakA Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),Perron.green D hg x z*((Z n).v z)^(p n))-
        Perron.green D hg x (ξ a n)*(2*Real.pi*massA (sameCenterRadial Z (ξ a) hp hq n))|≤
          C*(peakScale Z (ξ a) n)^γ ∧
      |(p n/peakB Z (ξ a) n)*(∫z in ball (ξ a n) (2*r),Perron.green D hg x z*((Z n).u z)^(q n))-
        Perron.green D hg x (ξ a n)*(2*Real.pi*massB (sameCenterRadial Z (ξ a) hp hq n))|≤
          C*(peakScale Z (ξ a) n)^γ := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hr2:2*r≤ρ:=by linarith
  have hm0:∀t∈Icc k₀ k₁,m<2*(1+t) ∧ m<2*(1+t⁻¹):=by
    intro t ht
    exact ⟨hmm.trans (hmass t ht).1,hmm.trans (hmass t ht).2⟩
  obtain ⟨CM,hCM,hM⟩:=Q.actual_physical_core_masses hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  obtain ⟨CT,hCT,hTest⟩:=H.actual_green_interaction_core_moments hp₀ hq₀ hγ hγ1 hm hm0 ha hρ (hball a ha) hr hr2 hT hTD hobs
  obtain ⟨B,hB,hK⟩:=green_moving_core_tests D hg hρ
    ((closedBall_subset_closedBall (by linarith : 3*ρ≤8*ρ)).trans (hball a ha)) hT hTD hobs
  refine ⟨CT+B*CM,by positivity,?_⟩
  filter_upwards [hM,hTest,(H.centers a ha).eventually (ball_mem_nhds _ hρ)] with n hM hTest hξ x hx
  have hk:=hK x hx (ξ a n) (ball_subset_closedBall hξ) (2*r) (by positivity) hr2
  have hb:=hk.2.1 (ξ a n) (mem_closedBall_self (by positivity : 0≤2*r))
  exact ⟨test_mass_error (hTest x hx).1 hM.1 hb,test_mass_error (hTest x hx).2 hM.2 hb⟩

end PlanarArxiv.Multicore
