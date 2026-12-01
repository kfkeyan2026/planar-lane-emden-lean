import PaperGroundStatePhysicalConclusion
import ComponentComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE ProjectedSchur

/-- At equal exponents, every positive system solution has equal actual
components on the closure. This follows from the original equations and
the already verified component comparison. -/
theorem equal_exponent_components (D:Domain) {p:ℝ} (hp:0<p) (Z:Solution D p p):
    EqOn Z.u Z.v (closure D.region):=by
  obtain ⟨M,hM⟩:=D.compact.exists_bound_of_continuousOn Z.continuous_u
  obtain ⟨N,hN⟩:=D.compact.exists_bound_of_continuousOn Z.continuous_v
  have hb:∀x∈closure D.region,Z.u x≤ max M N ∧Z.v x≤ max M N:=by
    intro x hx
    exact ⟨(le_abs_self _).trans ((hM x hx).trans (le_max_left M N)),
      (le_abs_self _).trans ((hN x hx).trans (le_max_right M N))⟩
  have hh:=Z.component_comparison_ordered hp le_rfl zero_lt_one
    (by simp only[div_self hp.ne',le_refl]) hb
  intro x hx
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  simpa only[div_self hp.ne',sub_self,abs_zero,mul_zero] using hh x hx

theorem equal_exponent_factors (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p):
    factorU D Z hp=factorV D Z hp:=by
  have he:=equal_exponent_components D (by linarith) Z
  have hroots:rootU D Z hp=rootV D Z hp:=by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [mulL2_ae (volume.restrict D.region) (fun x=>rootPower p (Z.u x))
      (rootPower_memLp D Z.continuous_u (by linarith :1≤p) ∞) f,
      mulL2_ae (volume.restrict D.region) (fun x=>rootPower p (Z.v x))
      (rootPower_memLp D Z.continuous_v (by linarith :1≤p) ∞) f,
      ae_restrict_mem D.isOpen.measurableSet] with x hu hv hx
    change rootU D Z hp f x=rootPower p (Z.u x)*f x at hu
    change rootV D Z hp f x=rootPower p (Z.v x)*f x at hv
    rw[hu,hv,he (subset_closure hx)]
  exact congrArg (fun A=>A.comp (valueMap (by norm_num) D.isOpen
    (D.compact.isBounded.subset subset_closure))) hroots

/-- The physical Schur form at the scalar endpoint is exactly the
usual scalar Dirichlet Morse quadratic form. No scalar index formula
is assumed or asserted by this reduction. -/
theorem symmetric_physicalQ_scalar (D:Domain) {p:ℝ} (hp:2≤p) (Z:Solution D p p)
    (s:Energy D.isOpen):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    physicalQ D Z hp hp s=‖s‖^2-p*(∫x in D.region,(Z.u x)^(p-1)*(j s x)^2):=by
  have hf:=equal_exponent_factors D hp Z
  have hw:weightV D Z hp=weightU D Z hp:=by unfold weightV weightU;rw[←hf]
  rw[physicalQ_eq_schur]
  unfold groundStateSchur
  rw[hw,sub_self,smul_zero]
  simp only[schur,mul_zero,add_zero,sub_apply,inner_sub_left]
  have ha:(1/2:ℝ) • (weightU D Z hp+weightU D Z hp)=weightU D Z hp:=by module
  rw[ha]
  change _-inner ℝ ((factorU D Z hp).adjoint (factorU D Z hp s)) s=_
  rw[adjoint_inner_left,real_inner_self_eq_norm_sq]
  change _-‖mulL2 (volume.restrict D.region) (fun x=>rootPower p (Z.u x)) _
    (valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure) s)‖^2=_
  rw[rootPower_multiplier_norm _ p (by linarith)
    ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx=>Z.positive_u x hx)]
  change inner ℝ s s-_= _
  rw[real_inner_self_eq_norm_sq]

end PlanarArxiv.GroundStateEnergy
