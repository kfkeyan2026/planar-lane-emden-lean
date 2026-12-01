import PaperIdentificationActualEnergyError
import PaperIdentificationPhysicalEnergy
import PaperIdentificationScalarBounds
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_core_energy {D:Domain}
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
    ∃C>0,∀ᶠn in atTop,
      let sol:=sameCenterRadial Z (ξ a) hp hq n
      Integrable (fun y:Plane=>normalizedEnergySource (q n) (sol.u ‖y‖)) ∧
      Integrable (fun y:Plane=>normalizedEnergySource (p n) (sol.v ‖y‖)) ∧
      |p n*(∫z in ball (ξ a n) (2*r),((Z n).u z)^(q n+1))-
        peakA Z (ξ a) n*peakB Z (ξ a) n*(∫y:Plane,normalizedEnergySource (q n) (sol.u ‖y‖))|
          ≤C*(peakScale Z (ξ a) n)^γ ∧
      |q n*(∫z in ball (ξ a n) (2*r),((Z n).v z)^(p n+1))-
        peakA Z (ξ a) n*peakB Z (ξ a) n*(∫y:Plane,normalizedEnergySource (p n) (sol.v ‖y‖))|
          ≤C*(peakScale Z (ξ a) n)^γ := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  obtain ⟨c,hc,B,hB,hamp⟩:=H.all_amplitudes_bounded (hk₀.trans_le hkI.1) hκ
  obtain ⟨C,hC,herr⟩:=Q.actual_energy_error hconn hp hq hpt hqt hk₀ hratio hκ hJ hγ hγ1
    hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  refine ⟨B^2*C,by positivity,?_⟩
  filter_upwards [herr,hamp,H.normalization a ha,(H.centers a ha).eventually (ball_mem_nhds _ hρ),
    H.normalized_fields_core_continuous ha hρ (hball a ha) (by linarith : 2*r≤ρ)]
    with n herr hamp hN hξ hcont
  have hlocal:ball (ξ a n) (2*r)⊆D.region:=by
    intro z hz
    apply hball a ha
    have ht:=dist_triangle z (ξ a n) (a:Plane)
    have h1:=mem_ball.mp hz
    have h2:=mem_ball.mp hξ
    exact mem_closedBall.mpr (by linarith)
  have hiu:=normalized_core_energy_integrable (hq₀ n) hcont.1
  have hiv:=normalized_core_energy_integrable (hp₀ n) hcont.2
  have hu:=herr.1.energy_integral_difference hiu
  have hv:=herr.2.energy_integral_difference hiv
  have heU:=normalized_core_energy_integral (hq₀ n) hN.2.2.1 hN.1 hN.2.1 hN.2.2.2.2.1
    (Z n).u (ξ a n) (fun z hz=>((Z n).positive_u z (hlocal hz)).le)
  have heV:=normalized_core_energy_integral (hp₀ n) hN.2.2.1 hN.2.1 hN.1 hN.2.2.2.1
    (Z n).v (ξ a n) (fun z hz=>((Z n).positive_v z (hlocal hz)).le)
  have hAB:peakA Z (ξ a) n*peakB Z (ξ a) n≤B^2:=by
    have hh:=mul_le_mul (hamp a ha).2.1 (hamp a ha).2.2.2 hN.2.1.le hB.le
    nlinarith only [hh]
  have hmul {x y:ℝ} (hh:|x-y|≤C*(peakScale Z (ξ a) n)^γ):
      |peakA Z (ξ a) n*peakB Z (ξ a) n*x-peakA Z (ξ a) n*peakB Z (ξ a) n*y|
        ≤B^2*C*(peakScale Z (ξ a) n)^γ:=by
    rw [←mul_sub,abs_mul,abs_of_pos (mul_pos hN.1 hN.2.1)]
    exact (mul_le_mul hAB hh (abs_nonneg _) (sq_nonneg B)).trans_eq (by ring)
  refine ⟨hu.1,hv.1,?_,?_⟩
  · rw [heU]
    exact hmul hu.2
  · rw [heV,mul_comm (peakB Z (ξ a) n) (peakA Z (ξ a) n)]
    exact hmul hv.2

end PlanarArxiv.Multicore
