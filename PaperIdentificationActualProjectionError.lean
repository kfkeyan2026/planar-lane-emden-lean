import PaperIdentificationCoreProjectionBound
import PaperIdentificationPhysicalSourceError
import PaperIdentificationCoefficientAccuracy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower
local notation "Plane" => PlanarPDE.Plane

theorem QuantizedFiniteCores.actual_radial_projection_errors {D:Domain}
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
    {a:closure D.region} (ha:a∈Q.atoms.points) {r:ℝ} (hr:0<r) (hrρ:4*r≤ρ) :
    ∃c>0,∃C>0,∀ᶠn in atTop,∀x:Plane,
      |GreenOperator.potential D hg ((ball (ξ a n) (2*r)).indicator (fun z=>((Z n).v z)^(p n))) x-
        GreenOperator.potential D hg (fun z=>(max (actualRadialCellV Z (ξ a) hp hq n z) 0)^(p n)) x|+
      |GreenOperator.potential D hg ((ball (ξ a n) (2*r)).indicator (fun z=>((Z n).u z)^(q n))) x-
        GreenOperator.potential D hg (fun z=>(max (actualRadialCellU Z (ξ a) hp hq n z) 0)^(q n)) x|≤
          C*Real.exp (-c*p n) := by
  have H:=Q.entry ρ hρ hball hsep ξ (Eventually.of_forall (fun n a ha=>hmax a ha n))
  have hkI:κ∈Icc k₀ k₁:=isClosed_Icc.mem_of_tendsto hκ (Eventually.of_forall hratio)
  have hk:0<κ:=hk₀.trans_le hkI.1
  obtain ⟨K,hK,hpot⟩:=physical_core_projection_error_bound D hg
  obtain ⟨C,hC,herr⟩:=Q.actual_source_error hconn hp hq hpt hqt hk₀ hratio hκ hJ
    hγ.le hγ1 hm hmm hmass hρ hball hsep ξ hmax ha hr hrρ
  obtain ⟨b,hb,M,hM,hamp⟩:=H.all_amplitudes_bounded hk hκ
  obtain ⟨c,hc,hscale⟩:=H.all_scales_exponentially_small hpt hk hκ hγ
  have hscale_nonneg (n:ℕ):0≤(peakScale Z (ξ a) n)^γ:=
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  let E:=fun n=>2*K*M*C*(1+|Real.log (1/peakScale Z (ξ a) n)|)*(peakScale Z (ξ a) n)^γ
  have hE:ExpSmall p E:=ExpSmall.of_scale_log_bound hpt hc
    (fun n=>Real.sqrt_nonneg _) (hscale.mono (fun _ hn=>hn a ha))
    (H.fixed_ratio_scalar_limits hk hκ ha).2.2 (Eventually.of_forall (fun n=>by
      change |E n|≤E n
      exact le_of_eq (abs_of_nonneg (by
        have hs:=hscale_nonneg n
        dsimp [E]
        positivity))))
  obtain ⟨c₁,hc₁,C₁,hC₁,hE⟩:=hE
  refine ⟨c₁,hc₁,C₁,hC₁,?_⟩
  filter_upwards [herr,hamp,H.normalization a ha,H.actual_radial_cells_classical hp hq ha,hE]
    with n herr hamp hN hcell hE x
  have hcore:ball (ξ a n) (2*r)⊆D.region:=by
    intro y hy
    apply hball a ha
    have hd:=dist_triangle y (ξ a n) (a:Plane)
    have hda:=mem_closedBall.mp (hmax a ha n).1
    have hdy:=mem_ball.mp hy
    rw [mem_closedBall]
    linarith
  have hsource:=actual_physical_source_error_identity Z (ξ a) hp hq n hcore
    hN.1 hN.2.1 hN.2.2.1 hN.2.2.2.1 hN.2.2.2.2.1
  have hU:=hpot (fun z=>((Z n).v z)^(p n))
    (fun z=>(max (actualRadialCellV Z (ξ a) hp hq n z) 0)^(p n))
    (actualCoreSourceErrorU Z (ξ a) hp hq (2*r) n)
    ((Z n).continuous_v.rpow_const (fun _ _=>Or.inr (hp₀ n).le))
    (((hcell.2.1.continuous.max continuous_const).rpow_const (fun _=>Or.inr (hp₀ n).le)).continuousOn)
    (ball (ξ a n) (2*r)) measurableSet_ball γ (peakScale Z (ξ a) n) C (peakA Z (ξ a) n/q n)
    hN.2.2.1 hC.le (div_nonneg hN.1.le (hq₀ n).le) herr.1 (ξ a n) hsource.1 x
  have hV:=hpot (fun z=>((Z n).u z)^(q n))
    (fun z=>(max (actualRadialCellU Z (ξ a) hp hq n z) 0)^(q n))
    (actualCoreSourceErrorV Z (ξ a) hp hq (2*r) n)
    ((Z n).continuous_u.rpow_const (fun _ _=>Or.inr (hq₀ n).le))
    (((hcell.1.continuous.max continuous_const).rpow_const (fun _=>Or.inr (hq₀ n).le)).continuousOn)
    (ball (ξ a n) (2*r)) measurableSet_ball γ (peakScale Z (ξ a) n) C (peakB Z (ξ a) n/p n)
    hN.2.2.1 hC.le (div_nonneg hN.2.1.le (hp₀ n).le) herr.2 (ξ a n) hsource.2 x
  have hAu:peakA Z (ξ a) n/q n≤M:=
    (div_le_self hN.1.le (hq n).le).trans (hamp a ha).2.1
  have hBv:peakB Z (ξ a) n/p n≤M:=
    (div_le_self hN.2.1.le (hp n).le).trans (hamp a ha).2.2.2
  have hnon:0≤K*C*(1+|Real.log (peakScale Z (ξ a) n)|)*(peakScale Z (ξ a) n)^γ:=by
    have hs:=hscale_nonneg n
    positivity
  have hu:=mul_le_mul_of_nonneg_right hAu hnon
  have hv:=mul_le_mul_of_nonneg_right hBv hnon
  have hlog:|Real.log (peakScale Z (ξ a) n)|=|Real.log (1/peakScale Z (ξ a) n)|:=by
    simp only [one_div,Real.log_inv,abs_neg]
  apply le_trans ?_ ((le_abs_self (E n)).trans hE)
  dsimp only [E]
  rw [hlog] at hU hV hu hv
  nlinarith only [hU,hV,hu,hv]

end PlanarArxiv.Multicore
