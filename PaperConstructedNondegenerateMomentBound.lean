import ConstructedNondegenerateMomentBound
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateMomentIdentity
import PaperTransportCorrectionForcingData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ConstructedNondegenerate RadialPower.TransportCorrection RadialPower.Nondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Residual.Spatial Matching
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

def testingMass:ℝ:=∫y:E,Real.exp (RadialShooting.equalProfile ‖y‖)

theorem testingMass_nonneg : 0≤testingMass := integral_nonneg (fun _=>(Real.exp_pos _).le)

/-- The genuine scale-independent L1 bound controls each testing moment. -/
theorem testing_moment_abs_bound {Ω:Set E} (hΩm:MeasurableSet Ω) {χ:ℝ→ℝ} (hχ:Continuous χ)
    (hχb:∀r,|χ r|≤1) {δ:ℝ} (hδ:0<δ) (ξ:E) (h:Fin 2)
    {T:E→ℝ} {B:ℝ} (hB:0≤B) (hT:∀x∈Ω,|T x|≤B) :
    |∫x in Ω,translationTestingWeight χ δ ξ h x*T x|≤testingMass*B := by
  obtain ⟨hi,hbound⟩:=translationTestingWeight_integrable_bound hχ hχb hδ ξ h
  have hI:(∫x in Ω,|translationTestingWeight χ δ ξ h x|)≤testingMass:=by
    have hs:=setIntegral_le_integral hi.abs (ae_of_all _ (fun _=>abs_nonneg _)) (s:=Ω)
    exact hs.trans (by simpa only [one_mul,testingMass] using hbound)
  have hh:=norm_integral_le_of_norm_le (hi.abs.integrableOn.mul_const B)
    (show ∀ᵐx ∂volume.restrict Ω,
      ‖translationTestingWeight χ δ ξ h x*T x‖≤|translationTestingWeight χ δ ξ h x| * B from by
      filter_upwards [self_mem_ae_restrict hΩm] with x hx
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (hT x hx) (abs_nonneg _))
  rw [Real.norm_eq_abs,integral_mul_const] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hI hB)

variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
  {K:Set (Fin N→E)} {d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
  {χ:ℝ→ℝ} {η C:ℝ} {a:ActualNonlinearCorrection d χ η C} {i:Fin N} {k:Fin 2}

def dataTangentU (D:ActualTransportDifferentialData d χ a i k):E→ℝ :=
  fun x=>closedDatumExtension D.DBU x+closedDatumExtension D.dw.1 x

def dataTangentV (D:ActualTransportDifferentialData d χ a i k):E→ℝ :=
  fun x=>closedDatumExtension D.DBV x+closedDatumExtension D.dw.2 x

theorem differential_total_transport_identity (D:ActualTransportDifferentialData d χ a i k)
    (ζ:ℝ→ℝ) {x:E} (hx:x∈Ω) :
    (dataTangentU D x+dataTangentV D x)+ζ ‖x-d.ξ i‖*
      coordinatePartial (fun y=>(d.sumU y+a.φ y)+(d.sumV y+a.ψ y)) k x=
    (deriv (TransportData.projectionU hΩ hb hg d.p d.κ d.hp d.hq D.Z D.RU ζ d.ξ
      (configurationCoordinateDirection i k) x) 0+D.transportedU ζ x)+
    (deriv (TransportData.projectionV hΩ hb hg d.p d.κ d.hp d.hq D.Z D.RV ζ d.ξ
      (configurationCoordinateDirection i k) x) 0+D.transportedV ζ x) := by
  have hid:=actual_bcf_background_residual_transport_identities d D.Z D.RU D.RV
    D.hZ D.hUbase D.hVbase ζ i k D.SU D.SV D.BU D.BV D.DSU D.DSV D.DBU D.DBV
    D.hSU D.hSV D.hBU D.hBV D.hspec D.hvalues
  have hd:=hid x hx
  rw [hd.1,hd.2.1]
  obtain ⟨hu,hv,_hr,_hs⟩:=actual_background_residual_C1 d
  have huc:DifferentiableAt ℝ d.sumU x:=(hu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hvc:DifferentiableAt ℝ d.sumV x:=(hv.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hφ:DifferentiableAt ℝ a.φ x:=
    ((a.hφ.mono subset_closure).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hψ:DifferentiableAt ℝ a.ψ x:=
    ((a.hψ.mono subset_closure).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  rw [coordinatePartial_add (f:=fun y=>d.sumU y+a.φ y) (g:=fun y=>d.sumV y+a.ψ y)
    (huc.fun_add hφ) (hvc.fun_add hψ),coordinatePartial_add huc hφ,
    coordinatePartial_add hvc hψ]
  dsimp only [dataTangentU,dataTangentV,ActualTransportDifferentialData.transportedU,
    ActualTransportDifferentialData.transportedV,coordinatePartial,classicalPartial]
  ring

/-- Both parts of the transported total field come from the actual
background clauses and the transported correction, with no ordinary-gradient bound. -/
theorem differential_total_transport_bound (D:ActualTransportDifferentialData d χ a i k)
    {ζ:ℝ→ℝ} {σ Cd B:ℝ}
    (hdata:TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ
      (configurationCoordinateDirection i k) χ m σ η Cd)
    (hcorr:∀x∈Ω,|D.transportedU ζ x|+|D.transportedV ζ x|≤B) :
    ∀x∈Ω,|(dataTangentU D x+dataTangentV D x)+ζ ‖x-d.ξ i‖*
      coordinatePartial (fun y=>(d.sumU y+a.φ y)+(d.sumV y+a.ψ y)) k x|≤Cd/d.p+B := by
  intro x hx
  rw [differential_total_transport_identity D ζ hx]
  have hh:=(transport_data_forcing_pointwise hdata).1 x hx
  have hc:=hcorr x hx
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans (by linarith))

theorem actual_data_tangent_moment_bound (D:ActualTransportDifferentialData d χ a i k)
    {ζ:ℝ→ℝ} (hρ:0<ρ) (hχ:Continuous χ) (hζ:Continuous ζ) (hχb:∀r,|χ r|≤1)
    (hinside:∀j,ball (d.ξ j) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))
    (hχcut:∀r,2*ρ≤r→χ r=0)
    (hone:∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1) (hcut:∀r,7*ρ/2≤r→ζ r=0)
    {σ Cd B:ℝ} (hCd:0≤Cd) (hB:0≤B)
    (hdata:TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ
      (configurationCoordinateDirection i k) χ m σ η Cd)
    (hcorr:∀x∈Ω,|D.transportedU ζ x|+|D.transportedV ζ x|≤B) (j:Fin N) (h:Fin 2) :
    let s:=d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))
    |s*actualTangentMoment d χ (dataTangentU D) (dataTangentV D) j h+
      (if i=j then actualNonlinearTranslationGram d χ a j h k else 0)|≤
        s*(testingMass*(Cd/d.p+B)) := by
  intro s
  have hp:0<d.p:=zero_lt_one.trans d.hp
  rw [actual_tangent_moment_identity d a hρ hχ hζ hinside hsep hχcut hone hcut
    (dataTangentU D) (dataTangentV D)
    ((closedDatumExtension D.DBU).continuous.add (closedDatumExtension D.dw.1).continuous)
    ((closedDatumExtension D.DBV).continuous.add (closedDatumExtension D.dw.2).continuous)]
  rw [abs_mul,abs_of_pos (mul_pos hp (Real.exp_pos _))]
  apply mul_le_mul_of_nonneg_left _ (mul_pos hp (Real.exp_pos _)).le
  exact testing_moment_abs_bound measurableSet_ball hχ hχb (Real.exp_pos _) (d.ξ j) h
    (add_nonneg (div_nonneg hCd hp.le) hB) (fun x hx=>
      differential_total_transport_bound D hdata hcorr x
        (hinside j ((ball_subset_ball (by linarith : 3*ρ≤4*ρ)) hx)))

end PlanarArxiv.Construction
