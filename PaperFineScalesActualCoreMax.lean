import FineScalesActualCoreMax
import FineScalesWholeCoreMax
import FineScalesPhysicalInnerMax
import PaperIndividualPeaksActualPhysicalPeaks

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open RadialPower.IndividualPeaks RadialPower.FineScales
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open IndividualPeaks TransportCorrection ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem actual_critical_peaks_are_whole_core_maxima {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η C₀:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hC₀:0 < C₀) :
    ∃ρs P:ℝ,0 < ρs ∧ ρs ≤ ρ/2 ∧ 0 < P ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
        let U:=fun x:Plane=>d.sumU x+a.φ x
        let V:=fun x:Plane=>d.sumV x+a.ψ x
        δ ≤ ρs ∧
        (∀x:Plane,‖x-d.ξ i‖ < δ → fderiv ℝ U x=0 → IsMaxOn U (closedBall (d.ξ i) ρs) x) ∧
        (∀x:Plane,‖x-d.ξ i‖ < δ → fderiv ℝ V x=0 → IsMaxOn V (closedBall (d.ξ i) ρs) x) := by
  obtain ⟨r,c,Pi,C,hr,hr1,hc,hPi,hC,hi⟩:=actual_normalized_inner_peaks
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀
  obtain ⟨ρs,Pl,hρs,hρsρ,hPl,hl⟩:=actual_critical_point_localization
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hr
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0:=(concentrationRate_compact_bounds hk₀
    (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  obtain ⟨Ps,hPs,hs⟩:=uniform_physical_scale_small (E:=H) hlam hρs
  refine ⟨ρs,Pi+Pl+Ps,hρs,hρsρ,by positivity,?_⟩
  intro d hp a i δ U V
  have hpI:Pi ≤ d.p:=by linarith
  have hpL:Pl ≤ d.p:=by linarith
  have hpS:Ps ≤ d.p:=by linarith
  have hp0:0 < d.p:=zero_lt_one.trans d.hp
  have hq0:0 < d.κ*d.p:=zero_lt_one.trans d.hq
  have hδ:0 < δ:=Real.exp_pos _
  have hA:0 < amplitudeU d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1):=Real.exp_pos _
  have hB:0 < amplitudeV d.p (d.κ*d.p) (d.p*concentrationRate d.κ+(d.z i).1):=Real.exp_pos _
  have hδρ:δ ≤ ρs:=(hs d.p (concentrationRate d.κ) (d.z i).1 hpS
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (d.hz i).1).2
  have hδr:δ*r ≤ ρs:=(mul_le_mul_of_nonneg_left hr1 hδ.le).trans (by simpa only [mul_one] using hδρ)
  obtain ⟨yU,yV,hU,hV,_hdist⟩:=(hi d hpI a i).2.2.2.2
  have hphysU:=physical_peak_of_inner_peak U (d.ξ i) yU hδ hq0 hA hU
  have hphysV:=physical_peak_of_inner_peak V (d.ξ i) yV hδ hp0 hB hV
  have hmaxU:=physical_max_of_normalized_max U (d.ξ i) yU hδ hq0 hA hU.maximal
  have hmaxV:=physical_max_of_normalized_max V (d.ξ i) yV hδ hp0 hB hV.maximal
  have hloc:=hl d hpL a i
  have hΩcore:closedBall (d.ξ i) ρs⊆Ω:=by
    intro x hx
    apply hinside d.ξ d.hξ i
    rw [mem_ball]
    exact lt_of_le_of_lt (mem_closedBall.mp hx) (by linarith)
  have hu:ContDiffOn ℝ 2 d.sumU Ω:=by
    exact (ContDiffOn.sum (fun j _=>(d.hspec j).2.2.1)).mono subset_closure
  have hv:ContDiffOn ℝ 2 d.sumV Ω:=by
    exact (ContDiffOn.sum (fun j _=>(d.hspec j).2.2.2.1)).mono subset_closure
  have hdiffU:∀x∈closedBall (d.ξ i) ρs,DifferentiableAt ℝ U x:=by
    intro x hx
    exact ((hu.contDiffAt (hΩ.mem_nhds (hΩcore hx))).differentiableAt (by norm_num)).add
      (((a.hφ.mono subset_closure).contDiffAt (hΩ.mem_nhds (hΩcore hx))).differentiableAt (by norm_num))
  have hdiffV:∀x∈closedBall (d.ξ i) ρs,DifferentiableAt ℝ V x:=by
    intro x hx
    exact ((hv.contDiffAt (hΩ.mem_nhds (hΩcore hx))).differentiableAt (by norm_num)).add
      (((a.hψ.mono subset_closure).contDiffAt (hΩ.mem_nhds (hΩcore hx))).differentiableAt (by norm_num))
  have hwholeU:=whole_core_max_of_radial_decrease (mul_pos hδ hr) hδr hdiffU hmaxU
    (fun x hx hy=>(hloc.1 x (by simpa only [mul_comm] using hx) hy).1)
  have hwholeV:=whole_core_max_of_radial_decrease (mul_pos hδ hr) hδr hdiffV hmaxV
    (fun x hx hy=>(hloc.1 x (by simpa only [mul_comm] using hx) hy).2)
  refine ⟨hδρ,?_,?_⟩
  · intro x hx hc
    have hxcore:x∈closedBall (d.ξ i) ρs:=by
      simpa only [mem_closedBall,dist_eq_norm] using hx.le.trans hδρ
    have hnearx:‖x-d.ξ i‖ ≤ δ*r:=by
      simpa only [mul_comm] using (hloc.2.1 x hxcore hc).le
    have he:=hphysU.2.2.2.2.2 x hnearx hc
    rw [he]
    exact hwholeU
  · intro x hx hc
    have hxcore:x∈closedBall (d.ξ i) ρs:=by
      simpa only [mem_closedBall,dist_eq_norm] using hx.le.trans hδρ
    have hnearx:‖x-d.ξ i‖ ≤ δ*r:=by
      simpa only [mul_comm] using (hloc.2.2 x hxcore hc).le
    have he:=hphysV.2.2.2.2.2 x hnearx hc
    rw [he]
    exact hwholeV

end PlanarArxiv.Construction
