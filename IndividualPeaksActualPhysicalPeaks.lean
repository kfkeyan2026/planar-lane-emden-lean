import IndividualPeaksPhysicalPeakTransport
import IndividualPeaksCriticalLocalization
import IndividualPeaksDisplacedHessian

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.IndividualPeaks
open ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A critical point which is the unique critical point of the fixed physical
core, a strict local maximum, and has an injective ordinary Hessian. -/
structure PhysicalCorePeak (U:Plane→ℝ) (ξ:Plane) (ρs:ℝ) (x:Plane) : Prop where
  mem_ball : x∈ball ξ ρs
  critical : fderiv ℝ U x=0
  local_max : IsLocalMax U x
  strict_local : ∀ᶠz in 𝓝[≠] x,U z < U x
  nondegenerate : Function.Injective (fderiv ℝ (fderiv ℝ U) x)
  center_le : U ξ ≤ U x
  unique : ∀z∈closedBall ξ ρs,fderiv ℝ U z=0→z=x

theorem actual_physical_individual_peaks {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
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
    ∃ρs P C Ch:ℝ,0 < ρs ∧ ρs ≤ ρ/2 ∧ 0 < P ∧ 0 < C ∧ 0 < Ch ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      ∀a:ActualNonlinearCorrection d χ η C₀,∀i:Fin N,
        let L:=d.p*concentrationRate d.κ+(d.z i).1
        let δ:=Real.exp (-L)
        let A:=amplitudeU d.p (d.κ*d.p) L
        let B:=amplitudeV d.p (d.κ*d.p) L
        let ε:=Real.exp (-(d.p*concentrationRate d.κ))
        let s:=massRatioParameter globalSolution d.κ
        let U:=fun x:Plane=> d.sumU x+a.φ x
        let V:=fun x:Plane=> d.sumV x+a.ψ x
        ∃xU xV:Plane,PhysicalCorePeak U (d.ξ i) ρs xU ∧
          PhysicalCorePeak V (d.ξ i) ρs xV ∧
          ‖xU-d.ξ i‖ < δ ∧ ‖xV-d.ξ i‖ < δ ∧
          ‖xU-d.ξ i‖+‖xV-d.ξ i‖ ≤ C*d.p*δ*ε^η ∧
          ‖((d.κ*d.p)*δ^2/A) • fderiv ℝ (fderiv ℝ U) xU-
              (-(1:ℝ)/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖+
          ‖(d.p*δ^2/B) • fderiv ℝ (fderiv ℝ V) xV-
              (-Real.exp s/2) • ((innerSL ℝ (E:=Plane)).restrictScalars ℝ)‖ ≤ Ch/d.p := by
  obtain ⟨r,c,Pi,C,hr,hr1,hc,hPi,hC,hi⟩:=actual_normalized_inner_peaks
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀
  obtain ⟨ρs,Pl,hρs,hρsρ,hPl,hl⟩:=actual_critical_point_localization
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hr
  obtain ⟨Ph,Ch,hPh,hCh,hh⟩:=actual_normalized_hessian_at_displaced_points
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀ hC
  let lam0:=k₀/(2*(1+k₁))
  have hlam:0 < lam0:=(concentrationRate_compact_bounds hk₀
    (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  obtain ⟨Ps,hPs,hs⟩:=uniform_physical_scale_small (E:=H) hlam hρs
  refine ⟨ρs,Pi+Pl+Ph+Ps,C,Ch,hρs,hρsρ,by positivity,hC,hCh,?_⟩
  intro d hp a i L δ A B ε s U V
  have hpI:Pi ≤ d.p:=by linarith
  have hpL:Pl ≤ d.p:=by linarith
  have hpH:Ph ≤ d.p:=by linarith
  have hpS:Ps ≤ d.p:=by linarith
  have hp0:0 < d.p:=zero_lt_one.trans d.hp
  have hq0:0 < d.κ*d.p:=zero_lt_one.trans d.hq
  have hδ:0 < δ:=Real.exp_pos _
  have hA:0 < A:=Real.exp_pos _
  have hB:0 < B:=Real.exp_pos _
  have hδρ:δ ≤ ρs:=(hs d.p (concentrationRate d.κ) (d.z i).1 hpS
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (d.hz i).1).2
  obtain ⟨yU,yV,hU,hV,hdist⟩:=(hi d hpI a i).2.2.2.2
  let xU:=d.ξ i+δ•yU
  let xV:=d.ξ i+δ•yV
  have hnU:‖xU-d.ξ i‖=δ*‖yU‖:=by
    simp only [xU,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  have hnV:‖xV-d.ξ i‖=δ*‖yV‖:=by
    simp only [xV,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
  have hyU:‖yU‖ < r:=by simpa only [mem_ball,dist_zero_right] using hU.mem_ball
  have hyV:‖yV‖ < r:=by simpa only [mem_ball,dist_zero_right] using hV.mem_ball
  have hxU:‖xU-d.ξ i‖ < δ:=by
    rw [hnU]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (hyU.trans_le hr1) hδ
  have hxV:‖xV-d.ξ i‖ < δ:=by
    rw [hnV]
    simpa only [mul_one] using mul_lt_mul_of_pos_left (hyV.trans_le hr1) hδ
  have hphysU:=physical_peak_of_inner_peak U (d.ξ i) yU hδ hq0 hA hU
  have hphysV:=physical_peak_of_inner_peak V (d.ξ i) yV hδ hp0 hB hV
  have hloc:=hl d hpL a i
  have hpeakU:PhysicalCorePeak U (d.ξ i) ρs xU:=by
    refine ⟨?_,hphysU.1,hphysU.2.1,hphysU.2.2.1,hphysU.2.2.2.1,hphysU.2.2.2.2.1,?_⟩
    · simpa only [mem_ball,dist_eq_norm] using hxU.trans_le hδρ
    · intro z hz hzc
      apply hphysU.2.2.2.2.2 z
      · simpa only [mul_comm] using (hloc.2.1 z hz hzc).le
      · exact hzc
  have hpeakV:PhysicalCorePeak V (d.ξ i) ρs xV:=by
    refine ⟨?_,hphysV.1,hphysV.2.1,hphysV.2.2.1,hphysV.2.2.2.1,hphysV.2.2.2.2.1,?_⟩
    · simpa only [mem_ball,dist_eq_norm] using hxV.trans_le hδρ
    · intro z hz hzc
      apply hphysV.2.2.2.2.2 z
      · simpa only [mul_comm] using (hloc.2.2 z hz hzc).le
      · exact hzc
  refine ⟨xU,xV,hpeakU,hpeakV,hxU,hxV,?_,?_⟩
  · rw [hnU,hnV]
    calc
      δ*‖yU‖+δ*‖yV‖=δ*(‖yU‖+‖yV‖):=by ring
      _ ≤ δ*(C*d.p*ε^η):=mul_le_mul_of_nonneg_left hdist hδ.le
      _=C*d.p*δ*ε^η:=by ring
  · have hdyU:‖yU‖ ≤ C*d.p*ε^η:=by linarith [norm_nonneg yV]
    have hdyV:‖yV‖ ≤ C*d.p*ε^η:=by linarith [norm_nonneg yU]
    have hess:=hh d hpH a i yU yV hdyU hdyV
    have heU:=(normalized_physical_derivatives U (d.ξ i) yU hδ hq0 hA).2.1
    have heV:=(normalized_physical_derivatives V (d.ξ i) yV hδ hp0 hB).2.1
    rw [heU,heV] at hess
    exact hess

end RadialPower.IndividualPeaks
