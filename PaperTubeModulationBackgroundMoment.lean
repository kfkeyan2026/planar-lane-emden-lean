import TubeModulationGramEquiv
import PaperTubeModulationBackgroundGram
import PaperConstructedNondegenerateMomentBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Residual.Spatial Matching ConstructedNondegenerate
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
  {K:Set (Fin N→E)}

/-- Exact ordinary moment decomposition for the approximate background.
No nonlinear correction or corrected tangent matrix occurs. -/
theorem background_ordinary_moment_identity
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    {χ ζ:ℝ→ℝ}
    (hρ:0<ρ) (hχ:Continuous χ) (hζ:Continuous ζ)
    (hinside:∀j,ball (d.ξ j) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))
    (hχcut:∀r,2*ρ≤r→χ r=0)
    (hone:∀r, 0 ≤ r → r ≤ 13*ρ/4 → ζ r=1) (hcut:∀r,7*ρ/2≤r→ζ r=0)
    (YU YV:E→ℝ) (hYU:Continuous YU) (hYV:Continuous YV)
    (i j:Fin N) (k h:Fin 2) :
    let s:=d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))
    s*actualTangentMoment d χ YU YV j h+
        (if i=j then backgroundTranslationGram d χ j h k else 0)=
      s*(∫x in ball (d.ξ j) (3*ρ),d.testingWeight χ (j,h) x*
        ((YU x+YV x)+ζ ‖x-d.ξ i‖*
          coordinatePartial (fun y=>d.sumU y+d.sumV y) k x)) := by
  classical
  intro s
  let F:=fun y=>d.sumU y+d.sumV y
  have hsub:closedBall (d.ξ j) (3*ρ)⊆Ω:=
    (closedBall_subset_ball (by linarith : 3*ρ<4*ρ)).trans (hinside j)
  have hFC:∀x∈closedBall (d.ξ j) (3*ρ),ContDiffAt ℝ 1 F x:=fun x hx=>
    (((actual_background_residual_C1 d).1.add (actual_background_residual_C1 d).2.1) x (hsub hx)).contDiffAt
      (hΩ.mem_nhds (hsub hx))
  have hQ:Continuous (d.testingWeight χ (j,h)):=translationTestingWeight_continuous hχ _ _ _
  have hI:IntegrableOn (fun x=>d.testingWeight χ (j,h) x*(YU x+YV x)) (ball (d.ξ j) (3*ρ)):=
    ((hQ.mul (hYU.add hYV)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hJ:IntegrableOn (fun x=>d.testingWeight χ (j,h) x*
      (ζ ‖x-d.ξ i‖*coordinatePartial F k x)) (ball (d.ξ j) (3*ρ)):=by
    have hz:Continuous (fun x:E=>ζ ‖x-d.ξ i‖):=hζ.comp (continuous_id.sub continuous_const).norm
    exact ((hQ.continuousOn.mul (hz.continuousOn.mul (coordinatePartial_continuousOn hFC k))).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hplateau (x:E):d.testingWeight χ (j,h) x*ζ ‖x-d.ξ i‖=
      if i=j then d.testingWeight χ (j,h) x else 0:=
    testing_cutoff_plateau hρ hsep hχcut hone hcut
      (fun l=>Real.exp (-(d.p*concentrationRate d.κ+(d.z l).1))) i j h x
  have he:(∫x in ball (d.ξ j) (3*ρ),d.testingWeight χ (j,h) x*
      (ζ ‖x-d.ξ i‖*coordinatePartial F k x))=
      if i=j then ∫x in ball (d.ξ j) (3*ρ),d.testingWeight χ (j,h) x*coordinatePartial F k x else 0:=by
    by_cases hij:i=j
    · rw [if_pos hij]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x=>by dsimp only; rw [←mul_assoc,hplateau,if_pos hij]
    · rw [if_neg hij]
      apply integral_eq_zero_of_ae
      exact Filter.Eventually.of_forall fun x=>by
        dsimp only
        rw [←mul_assoc,hplateau,if_neg hij,zero_mul]
        rfl
  change s*actualTangentMoment d χ YU YV j h+_ = s*(∫x in ball (d.ξ j) (3*ρ),
    d.testingWeight χ (j,h) x*((YU x+YV x)+ζ ‖x-d.ξ i‖*coordinatePartial F k x))
  have hsplit : (fun x:E=>d.testingWeight χ (j,h) x*((YU x+YV x)+ζ ‖x-d.ξ i‖*coordinatePartial F k x)) =
      (fun x:E=>d.testingWeight χ (j,h) x*(YU x+YV x)+d.testingWeight χ (j,h) x*(ζ ‖x-d.ξ i‖*coordinatePartial F k x)) := by
    funext x
    exact mul_add _ _ _
  rw [hsplit,integral_add hI hJ,he]
  have hbase:=testing_domain_integral_eq_ball hρ hinside hχcut
    (fun l=>Real.exp (-(d.p*concentrationRate d.κ+(d.z l).1))) j h (fun x=>YU x+YV x)
  change actualTangentMoment d χ YU YV j h=_ at hbase
  rw [hbase]
  by_cases hij:i=j
  · simp only [if_pos hij,backgroundTranslationGram]
    dsimp only [s,F,ActualLinearBackground.testingWeight]
    ring
  · simp only [if_neg hij,add_zero,ActualLinearBackground.testingWeight]


/-- A true BCF derivative of the approximate projection is identified with
the manuscript transport derivative minus the classical spatial derivative. -/
theorem background_bcf_transport_bound
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (Z:(Fin N→E)→Fin N→ℝ×ℝ) (RU RV:(Fin N→E)→Fin N→E→ℝ)
    (hUbase:EqOn (fun x=>∑j,matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq
      d.ξ (Z d.ξ) (RU d.ξ) j x) d.sumU Ω)
    (hVbase:EqOn (fun x=>∑j,matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq
      d.ξ (Z d.ξ) (RV d.ξ) j x) d.sumV Ω)
    (ζ χ:ℝ→ℝ) (i:Fin N) (k:Fin 2) {σ η Cd:ℝ}
    (BU BV:ℝ→closure Ω→ᵇℝ) (DBU DBV:closure Ω→ᵇℝ)
    (hBU:HasDerivAt BU DBU 0) (hBV:HasDerivAt BV DBV 0)
    (hvalues:∀ᶠt in 𝓝 (0:ℝ),let ξ:=d.ξ+t • configurationCoordinateDirection i k;
      ∀x:closure Ω,
      BU t x=(∑j,matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RU ξ) j x) ∧
      BV t x=(∑j,matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RV ξ) j x))
    (hdata:TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq Z RU RV ζ d.ξ
      (configurationCoordinateDirection i k) χ m σ η Cd) :
    ∀x∈Ω,|(closedDatumExtension DBU x+closedDatumExtension DBV x)+ζ ‖x-d.ξ i‖*
      coordinatePartial (fun y=>d.sumU y+d.sumV y) k x|≤Cd/d.p := by
  let U:=fun ξ x=>∑j,matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RU ξ) j x
  let V:=fun ξ x=>∑j,matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RV ξ) j x
  have hU:∀ᶠt in 𝓝 (0:ℝ),EqOn (U (d.ξ+t • configurationCoordinateDirection i k))
      (closedDatumExtension (BU t)) Ω := by
    filter_upwards [hvalues] with t ht
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (ht ⟨x,subset_closure hx⟩).1.symm
  have hV:∀ᶠt in 𝓝 (0:ℝ),EqOn (V (d.ξ+t • configurationCoordinateDirection i k))
      (closedDatumExtension (BV t)) Ω := by
    filter_upwards [hvalues] with t ht
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    exact (ht ⟨x,subset_closure hx⟩).2.symm
  obtain ⟨hu,hv,_hr,_hs⟩:=actual_background_residual_C1 d
  intro x hx
  have hDU:=bcf_coordinate_transport_hasDerivAt hΩ BU DBU hBU U d.ξ ζ i k hU (hu.congr hUbase) hx
  have hDV:=bcf_coordinate_transport_hasDerivAt hΩ BV DBV hBV V d.ξ ζ i k hV (hv.congr hVbase) hx
  have heU:fderiv ℝ (U d.ξ) x=fderiv ℝ d.sumU x:=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy=>hUbase hy))
  have heV:fderiv ℝ (V d.ξ) x=fderiv ℝ d.sumV x:=
    Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx) (fun y hy=>hVbase hy))
  have hh:=(transport_data_forcing_pointwise hdata).1 x hx
  change |deriv (fun t=>U (d.ξ+t • configurationCoordinateDirection i k)
      (x+t • configurationTransportVelocity ζ d.ξ (configurationCoordinateDirection i k) x)) 0|+
    |deriv (fun t=>V (d.ξ+t • configurationCoordinateDirection i k)
      (x+t • configurationTransportVelocity ζ d.ξ (configurationCoordinateDirection i k) x)) 0|≤Cd/d.p at hh
  rw [hDU.deriv,hDV.deriv] at hh
  simp only [classicalPartial,heU,heV] at hh
  rw [coordinatePartial_add ((hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
    ((hv.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))]
  have heq:(closedDatumExtension DBU x+closedDatumExtension DBV x)+ζ ‖x-d.ξ i‖*
      (coordinatePartial d.sumU k x+coordinatePartial d.sumV k x)=
      (closedDatumExtension DBU x+ζ ‖x-d.ξ i‖*coordinatePartial d.sumU k x)+
      (closedDatumExtension DBV x+ζ ‖x-d.ξ i‖*coordinatePartial d.sumV k x) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans hh

/-- The ordinary-background moment differs from minus its own translation
Gram only by the actual transported-background error. -/
theorem background_ordinary_moment_error_bound
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    {χ ζ:ℝ→ℝ} (hρ:0<ρ) (hχ:Continuous χ) (hζ:Continuous ζ) (hχb:∀r,|χ r|≤1)
    (hinside:∀j,ball (d.ξ j) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))
    (hχcut:∀r,2*ρ≤r→χ r=0)
    (hone:∀r, 0 ≤ r → r ≤ 13*ρ/4 → ζ r=1) (hcut:∀r,7*ρ/2≤r→ζ r=0)
    (YU YV:E→ℝ) (hYU:Continuous YU) (hYV:Continuous YV)
    (i j:Fin N) (k h:Fin 2) {Cd:ℝ} (hCd:0≤Cd)
    (htransport:∀x∈Ω,|(YU x+YV x)+ζ ‖x-d.ξ i‖*
      coordinatePartial (fun y=>d.sumU y+d.sumV y) k x|≤Cd/d.p) :
    |(d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)))*
      actualTangentMoment d χ YU YV j h+
      (if i=j then backgroundTranslationGram d χ j h k else 0)|≤
      testingMass*Cd*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)) := by
  have hp:0<d.p:=zero_lt_one.trans d.hp
  rw [background_ordinary_moment_identity d hρ hχ hζ hinside hsep hχcut hone hcut
    YU YV hYU hYV]
  rw [abs_mul,abs_of_pos (mul_pos hp (Real.exp_pos _))]
  have hh:=testing_moment_abs_bound (δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)))
    measurableSet_ball hχ hχb (Real.exp_pos _)
    (d.ξ j) h (div_nonneg hCd hp.le) (fun x hx=>htransport x
      (hinside j ((ball_subset_ball (by linarith : 3*ρ≤4*ρ)) hx)))
  calc
    _ ≤ (d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)))*(testingMass*(Cd/d.p)) :=
      mul_le_mul_of_nonneg_left hh (mul_pos hp (Real.exp_pos _)).le
    _ = _ := by field_simp [hp.ne']

end PlanarArxiv.Construction
