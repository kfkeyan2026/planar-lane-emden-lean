import ReducedCircleTransportPlateau
import ReducedCoordinateOperatorBound
import CorrectionDifferentialActualDerivatives
import ReducedC1ForceConfiguration
import ReducedGradientNorm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedC1
open Matching ProjectedLinear TransportCorrection ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- On a genuine transport plateau, both the moving value and moving
spatial gradient differentiate to the literal transport derivative and its
spatial gradient. The mixed derivative is a true HasDerivAt input. -/
theorem bcf_plateau_value_gradient_hasDerivAt {Ω:Set E} (hΩ:IsOpen Ω)
    (F:ℝ→closure Ω →ᵇ ℝ) (hF:DifferentiableAt ℝ F 0)
    (W:E→E) (v x:E) (hx:x∈Ω) (hW:∀ᶠy in 𝓝 x,W y=v)
    (hbase:ContDiffOn ℝ 1 (closedDatumExtension (F 0)) Ω)
    (hmixed:HasDerivAt (fun t=>fderiv ℝ (closedDatumExtension (F t)) (x+t • v))
      (fderiv ℝ (fun y=>closedDatumExtension (deriv F 0) y+
        fderiv ℝ (closedDatumExtension (F 0)) y v) x) 0) :
    let T := fun y=>deriv (fun t:ℝ=>closedDatumExtension (F t) (y+t • W y)) 0
    HasDerivAt (fun t=>closedDatumExtension (F t) (x+t • v)) (T x) 0 ∧
      HasDerivAt (fun t=>DeGiorgi.smoothGradField (closedDatumExtension (F t)) (x+t • v))
        (DeGiorgi.smoothGradField T x) 0 := by
  intro T
  have hline:HasDerivAt (fun t:ℝ=>x+t • v) v 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x
  have he := bcf_transport_scalar_plateau_deriv hΩ F (deriv F 0) hF.hasDerivAt
    W v x hx hW hbase
  have hv := bcf_family_moving_hasDerivAt_interior hΩ F (deriv F 0) hF.hasDerivAt
    (fun t:ℝ=>x+t • v) v hline (by simpa using hx)
    (by simpa using (hbase.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num))
  have hv' : HasDerivAt (fun t=>closedDatumExtension (F t) (x+t • v)) (T x) 0 := by
    rw [show T x=closedDatumExtension (deriv F 0) x+
      fderiv ℝ (closedDatumExtension (F 0)) x v from he.eq_of_nhds]
    simpa only [zero_smul,add_zero] using hv
  exact ⟨hv',moving_gradient_eq_gradient_transport hΩ F (deriv F 0) hF.hasDerivAt
    W v x hx hW hbase (fun t:ℝ=>x+t • v) (by simp) hmixed⟩

/-- The true full configuration derivative of the actual correction circle
jet is bounded by the coordinate estimates of Proposition 4.3. Every
coordinate is identified by derivative uniqueness, before the finite
configuration operator bound is applied. -/
theorem actual_correction_circle_operator_bound {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) {ρ:ℝ} (hρ:0<ρ) (ξ:Fin N→E)
    (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (Z:(Fin N→E)→((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ))
    (hZ:ContDiffAt ℝ 1 Z ξ)
    (hU:ContDiffOn ℝ 1 (closedDatumExtension (Z ξ).1.1) Ω)
    (hV:ContDiffOn ℝ 1 (closedDatumExtension (Z ξ).1.2) Ω)
    (ζ : ℝ → ℝ) (hone : ∀ s : ℝ, 0 ≤ s → s ≤ 13*ρ/4 → ζ s = 1)
    (hcut : ∀ s : ℝ, 7*ρ/2 ≤ s → ζ s = 0)
    {B Bc:ℝ} (hB:0≤B) (hcoord:∀i k,ActualCoordinateEstimates Z ζ ξ i k ρ B Bc)
    (j:Fin N) (θ:ℝ) (DF:(Fin N→E)→L[ℝ]ForceCircleJet)
    (hDF:HasFDerivAt (fun β=>actualForceCircleJet (fun β:Fin N→E=>β j) (3*ρ)
      (fun β=>closedDatumExtension (Z β).1.1) (fun β=>closedDatumExtension (Z β).1.2) β θ) DF ξ)
    (hmixed:∀i:Fin N,∀k:Fin 2,
      let ν:=configurationCoordinateDirection i k
      let Fc:=fun t:ℝ=>Z (ξ+t • ν)
      let x:=ξ j+(3*ρ) • circleNormal θ
      HasDerivAt (fun t=>fderiv ℝ (closedDatumExtension (Fc t).1.1) (x+t • ν j))
        (fderiv ℝ (fun y=>closedDatumExtension (deriv (fun t=>(Fc t).1.1) 0) y+
          fderiv ℝ (closedDatumExtension (Fc 0).1.1) y (ν j)) x) 0 ∧
      HasDerivAt (fun t=>fderiv ℝ (closedDatumExtension (Fc t).1.2) (x+t • ν j))
        (fderiv ℝ (fun y=>closedDatumExtension (deriv (fun t=>(Fc t).1.2) 0) y+
          fderiv ℝ (closedDatumExtension (Fc 0).1.2) y (ν j)) x) 0) :
    ‖DF‖≤(2*(N:ℝ))*B := by
  apply configuration_operator_norm_of_coordinate_bounds DF hB
  intro i k
  let ν:=configurationCoordinateDirection i k
  let Fc:=fun t:ℝ=>Z (ξ+t • ν)
  let x:=ξ j+(3*ρ) • circleNormal θ
  have hdist:‖x-ξ j‖=3*ρ := by
    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,circleNormal_norm,
      mul_one,abs_of_pos (by positivity : 0<3*ρ)]
  have hx: x∈Ω := hinside j (by simpa only [mem_ball,dist_eq_norm,hdist] using
    (show 3*ρ<4*ρ by linarith))
  have hann:|‖x-ξ j‖-3*ρ|<ρ/8 := by rw [hdist,sub_self,abs_zero]; positivity
  have hplateau := integration_circle_transport_velocity_plateau hρ ξ hinside hsep ζ hone hcut ν j hann
  have hline:HasDerivAt (fun t:ℝ=>ξ+t • ν) ν 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const ν).const_add ξ
  have hFc : ContDiffAt ℝ 1 Fc 0 := by
    have hc : ContDiffAt ℝ 1 (fun t:ℝ=>ξ+t • ν) 0 := by fun_prop
    have hz : ContDiffAt ℝ 1 Z (ξ+(0:ℝ) • ν) := by simpa using hZ
    exact hz.comp 0 hc
  have hbaseU:ContDiffOn ℝ 1 (closedDatumExtension (Fc 0).1.1) Ω := by simpa [Fc] using hU
  have hbaseV:ContDiffOn ℝ 1 (closedDatumExtension (Fc 0).1.2) Ω := by simpa [Fc] using hV
  obtain ⟨hu,hgu⟩ := bcf_plateau_value_gradient_hasDerivAt hΩ (fun t=>(Fc t).1.1)
    (hFc.fst.fst.differentiableAt (by norm_num)) (configurationTransportVelocity ζ ξ ν)
    (ν j) x hx hplateau hbaseU (hmixed i k).1
  obtain ⟨hv,hgv⟩ := bcf_plateau_value_gradient_hasDerivAt hΩ (fun t=>(Fc t).1.2)
    (hFc.fst.snd.differentiableAt (by norm_num)) (configurationTransportVelocity ζ ξ ν)
    (ν j) x hx hplateau hbaseV (hmixed i k).2
  have hpair := (hu.prodMk hv).prodMk (hgu.prodMk hgv)
  have hX (t:ℝ):(ξ+t • ν) j+(3*ρ) • circleNormal θ=x+t • ν j := by
    simp only [Pi.add_apply,Pi.smul_apply,x]
    abel
  have hDF' := hDF
  rw [show ξ=ξ+(0:ℝ) • ν by simp] at hDF'
  have hD := hDF'.comp_hasDerivAt 0 hline
  have hp : HasDerivAt (fun t:ℝ=>actualForceCircleJet (fun β:Fin N→E=>β j) (3*ρ)
      (fun β=>closedDatumExtension (Z β).1.1) (fun β=>closedDatumExtension (Z β).1.2)
      (ξ+t • ν) θ)
      ((actualCoordinateTransportU Z ζ ξ i k x,actualCoordinateTransportV Z ζ ξ i k x),
       (DeGiorgi.smoothGradField (actualCoordinateTransportU Z ζ ξ i k) x,
        DeGiorgi.smoothGradField (actualCoordinateTransportV Z ζ ξ i k) x)) 0 := by
    unfold actualCoordinateTransportU actualCoordinateTransportV
    simpa only [actualForceCircleJet,hX,Fc,ν] using hpair
  have he := hD.unique hp
  change ‖DF ν‖≤B
  rw [he]
  have hb := (hcoord i k).2.2.2 j x hann
  simp only [Prod.norm_mk,Real.norm_eq_abs,smoothGradField_norm_eq_fderiv]
  apply max_le <;> apply max_le <;> nlinarith only [hb.2.2,
    abs_nonneg (actualCoordinateTransportU Z ζ ξ i k x),
    abs_nonneg (actualCoordinateTransportV Z ζ ξ i k x),
    norm_nonneg (fderiv ℝ (actualCoordinateTransportU Z ζ ξ i k) x),
    norm_nonneg (fderiv ℝ (actualCoordinateTransportV Z ζ ξ i k) x)]

end RadialPower.ReducedC1
