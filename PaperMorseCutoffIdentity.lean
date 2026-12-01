import PaperMorseSymmetricReduction
import ProjectionGraphCompactTests

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap DeGiorgi
open scoped Topology ENNReal InnerProductSpace
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectionBoundaryGeometry
local notation "E" => PlanarPDE.Plane

theorem smoothGrad_mul_at {f g:E→ℝ} {x:E}
    (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x):
    smoothGradField (fun y=>f y*g y) x=f x • smoothGradField g x+g x • smoothGradField f x:=by
  ext i
  simp only [smoothGradField,PiLp.toLp_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  rw[fderiv_fun_mul hf hg]
  simp only [add_apply,smul_apply,smul_eq_mul]

/-- Exact localized energy algebra, for actual classical gradients. -/
theorem cutoff_gradient_identity {u η:E→ℝ} {x:E}
    (hu:DifferentiableAt ℝ u x) (hη:DifferentiableAt ℝ η x):
    ‖smoothGradField (fun y=>η y*u y) x‖^2=
      inner ℝ (smoothGradField u x) (smoothGradField (fun y=>η y^2*u y) x)+
        u x^2*‖smoothGradField η x‖^2:=by
  rw[smoothGrad_mul_at hη hu,smoothGrad_mul_at
    (show DifferentiableAt ℝ (fun y=>η y^2) x from hη.pow 2) hu]
  have hs:smoothGradField (fun y=>η y^2) x=(2*η x) • smoothGradField η x:=by
    simp only[pow_two]
    rw[smoothGrad_mul_at hη hη]
    module
  rw[hs,←real_inner_self_eq_norm_sq]
  simp only[inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    RCLike.conj_to_real,real_inner_self_eq_norm_sq]
  rw[real_inner_comm (smoothGradField η x) (smoothGradField u x)]
  ring

/-- The cutoff test is a true H01 vector. Its actual scalar Hessian value
is the annular gradient cost minus the nonlinear core mass. -/
theorem scalar_cutoff_energy (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p)
    (η:E→ℝ) (hη:ContDiff ℝ 1 η) (hηc:HasCompactSupport η)
    (hηs:tsupport η⊆D.region):
    ∃s:Energy D.isOpen,
      (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) s:
        E→ℝ)=ᵐ[volume.restrict D.region](fun x=>η x*Z.u x) ∧
      (fun x=>(s:Lp E 2 (volume.restrict D.region)) x)=ᵐ[volume.restrict D.region]
        smoothGradField (fun x=>η x*Z.u x) ∧
      physicalQ D Z hp hp s=
        (∫x in D.region,(Z.u x)^2*‖smoothGradField η x‖^2)-
        (p-1)*(∫x in D.region,η x^2*(Z.u x)^(p+1)):=by
  let μ:=volume.restrict D.region
  let u:=Z.u
  let φ:=fun x=>η x*u x
  let ψ:=fun x=>η x^2*u x
  have hu2:ContDiffOn ℝ 2 u D.region:=fun x hx=>(Z.smooth_u x hx).contDiffWithinAt
  have hu1:ContDiffOn ℝ 1 u D.region:=hu2.of_le (by norm_num)
  have hφc:HasCompactSupport φ:=hηc.mul_right
  have hφs:tsupport φ⊆D.region:=tsupport_mul_subset_left.trans hηs
  have hφ:ContDiff ℝ 1 φ:=(hη.contDiffOn.mul hu1).contDiff_of_tsupport_subset D.isOpen hφs
  have hψc:HasCompactSupport ψ:=by
    convert! (hηc.mul_right (f':=η)).mul_right (f':=u) using 1
    funext x
    simp only[ψ,pow_two,Pi.mul_apply]
  have hψs:tsupport ψ⊆D.region:=by
    simp only [ψ,pow_two]
    exact tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans hηs)
  have hψ:ContDiff ℝ 1 ψ:=((hη.pow 2).contDiffOn.mul hu1).contDiff_of_tsupport_subset D.isOpen hψs
  let w:=compactC1Witness D.isOpen hφ hφc
  have hφ01:MemH01 φ D.region:=compactC1_memH01 D.isOpen hφ hφc hφs
  obtain ⟨s,hs,hjs⟩:=h01_energy_representation (by norm_num) D.isOpen
    (D.compact.isBounded.subset subset_closure) hφ01 w
  have hae:(valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) s:E→ℝ)
      =ᵐ[μ]φ:=by rw[hjs];exact w.memLp.coeFn_toLp
  have hnorm:‖s‖^2=∫x in D.region,‖smoothGradField φ x‖^2:=by
    rw[←real_inner_self_eq_norm_sq,energy_inner_eq D.isOpen w w s s hs hs]
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>by
      change inner ℝ (smoothGradField φ x) (smoothGradField φ x)=_
      rw[real_inner_self_eq_norm_sq]
  have hcost:IntegrableOn (fun x=>u x^2*‖smoothGradField η x‖^2) D.region:=
    ((Z.continuous_u.pow 2).mul ((continuous_smoothGradField hη).norm.pow 2).continuousOn
      |>.integrableOn_compact D.compact).mono_set subset_closure
  have hmass:IntegrableOn (fun x=>η x^2*u x^(p+1)) D.region:=
    (((hη.continuous.pow 2).continuousOn).mul
      (Z.continuous_u.rpow_const (fun _ _=>Or.inr (by linarith)))
      |>.integrableOn_compact D.compact).mono_set subset_closure
  obtain ⟨hcross,hgreen⟩:=LevelTest.compact_green hu2 hψ hψc hψs
  have hgrad:(∫x in D.region,‖smoothGradField φ x‖^2)=
      (∫x in D.region,η x^2*u x^(p+1))+(∫x in D.region,u x^2*‖smoothGradField η x‖^2):=by
    calc
      _=(∫x in D.region,inner ℝ (smoothGradField u x) (smoothGradField ψ x)+
        u x^2*‖smoothGradField η x‖^2):=by
        apply setIntegral_congr_fun D.isOpen.measurableSet
        intro x hx
        exact cutoff_gradient_identity ((Z.smooth_u x hx).differentiableAt (by norm_num))
          (hη.differentiable one_ne_zero x)
      _=_:=by
        rw[integral_add hcross hcost,hgreen]
        congr 1
        apply setIntegral_congr_fun D.isOpen.measurableSet
        intro x hx
        change (-Laplacian.laplacian Z.u x)*(η x^2*Z.u x)=η x^2*(Z.u x)^(p+1)
        rw[Z.equation_u x hx,←equal_exponent_components D (by linarith) Z (subset_closure hx),
          Real.rpow_add (Z.positive_u x hx),Real.rpow_one]
        ring
  have hweight:(∫x in D.region,(Z.u x)^(p-1)*
      (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) s x)^2)=
      ∫x in D.region,η x^2*u x^(p+1):=by
    apply integral_congr_ae
    filter_upwards[hae,ae_restrict_mem D.isOpen.measurableSet] with x he hx
    rw[he]
    change (Z.u x)^(p-1)*(η x*Z.u x)^2=η x^2*(Z.u x)^(p+1)
    have hr:(Z.u x)^(p-1)*(Z.u x)^2=(Z.u x)^(p+1):=by
      rw[←Real.rpow_natCast,←Real.rpow_add (Z.positive_u x hx)]
      congr 1
      ring
    calc
      _=η x^2*((Z.u x)^(p-1)*(Z.u x)^2):=by ring
      _=_:=by rw[hr]
  refine ⟨s,hae,?_,?_⟩
  · rw[hs]
    exact w.weakGrad_memLp.coeFn_toLp
  ·
    rw[symmetric_physicalQ_scalar D hp Z,hnorm,hgrad,hweight]
    ring

end PlanarArxiv.GroundStateEnergy
