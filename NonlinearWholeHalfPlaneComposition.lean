import NonlinearHalfPlaneCompositionW22

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- An integrable zeroth-order majorant permits genuine W22 composition on unbounded open sets, including the entire half-plane. -/
theorem scalar_composition_W22_of_L4_linear_value {Ω:Set E} (hΩ:IsOpen Ω)
    {F:ℝ→ℝ} {u:E→ℝ} (hF:ContDiff ℝ 2 F) (hu:ContDiffOn ℝ 2 u Ω)
    {K₀ K₁ K₂:ℝ} (hK₀:0 ≤ K₀) (hK₁:0 ≤ K₁) (hK₂:0 ≤ K₂)
    (hscalar:∀x∈Ω,|F (u x)| ≤ K₀*|u x| ∧ |deriv F (u x)| ≤ K₁ ∧
      |deriv (deriv F) (u x)| ≤ K₂)
    (hU2:MemLp u 2 (volume.restrict Ω))
    (hD2:MemLp (fderiv ℝ u) 2 (volume.restrict Ω))
    (hD4:MemLp (fderiv ℝ u) 4 (volume.restrict Ω))
    (hH:MemLp (fun x=>iteratedFDeriv ℝ 2 u x) 2 (volume.restrict Ω)) :
    HasActualW22Bound (fun x=>F (u x)) Ω
      (K₀*lpNorm u 2 (volume.restrict Ω)+
        4*K₁*lpNorm (fderiv ℝ u) 2 (volume.restrict Ω)+
        4*K₁*lpNorm (fun x=>iteratedFDeriv ℝ 2 u x) 2 (volume.restrict Ω)+
        4*K₂*(lpNorm (fderiv ℝ u) 4 (volume.restrict Ω))^2) := by
  have hN:ContDiffOn ℝ 2 (fun x=>F (u x)) Ω := hF.comp_contDiffOn hu
  have hm0 : AEStronglyMeasurable (fun x=>F (u x)) (volume.restrict Ω) :=
    hN.continuousOn.aestronglyMeasurable hΩ.measurableSet
  have hpoint0:∀ᵐx ∂volume.restrict Ω,‖F (u x)‖ ≤ K₀*‖u x‖ :=
    (ae_restrict_mem hΩ.measurableSet).mono fun x hx=>by
      simpa only [Real.norm_eq_abs] using (hscalar x hx).1
  have hmaj0:=hU2.norm.const_mul K₀
  have h0:=hmaj0.mono' hm0 hpoint0
  have h0b:lpNorm (fun x=>F (u x)) 2 (volume.restrict Ω) ≤
      K₀*lpNorm u 2 (volume.restrict Ω) := by
    have hl:=lpNorm_le_of_ae_norm_le hm0 hmaj0 (hpoint0.mono fun x hx=>by
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hK₀,abs_abs] using hx)
    refine hl.trans_eq ?_
    simpa only [Pi.smul_def,smul_eq_mul,Real.nnnorm_of_nonneg hK₀,NNReal.coe_mk,
      lpNorm_norm hU2.aestronglyMeasurable] using
      lpNorm_const_smul K₀ (fun x=>‖u x‖) (volume.restrict Ω) (p:=2)
  have hm:AEStronglyMeasurable (fderiv ℝ (fun x=>F (u x))) (volume.restrict Ω) := by
    apply ContinuousOn.aestronglyMeasurable _ hΩ.measurableSet
    intro x hx
    exact (((hN x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hpoint:∀ᵐx ∂volume.restrict Ω,
      ‖fderiv ℝ (fun y=>F (u y)) x‖ ≤ K₁*‖fderiv ℝ u x‖ := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    have hd:=((hF.differentiable (by norm_num)) (u x)).hasDerivAt.comp_hasFDerivAt x
      (((hu x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
    change ‖fderiv ℝ (F ∘ u) x‖ ≤ _
    rw [hd.fderiv,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hscalar x hx).2.1 (norm_nonneg _)
  have hmaj:=hD2.norm.const_mul K₁
  have h1:=hmaj.mono' hm hpoint
  have h1b:lpNorm (fderiv ℝ (fun y=>F (u y))) 2 (volume.restrict Ω) ≤
      K₁*lpNorm (fderiv ℝ u) 2 (volume.restrict Ω) := by
    have hl:=lpNorm_le_of_ae_norm_le hm hmaj (hpoint.mono fun x hx=>by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hK₁ (norm_nonneg _))] using hx)
    refine hl.trans_eq ?_
    simpa only [Pi.smul_def,smul_eq_mul,Real.nnnorm_of_nonneg hK₁,NNReal.coe_mk,
      lpNorm_norm hD2.aestronglyMeasurable] using
      lpNorm_const_smul K₁ (fun x=>‖fderiv ℝ u x‖) (volume.restrict Ω) (p:=2)
  obtain ⟨h2,h2b⟩:=scalar_composition_hessian_L2 hΩ hF hu hK₁ hK₂
    (fun x hx=>(hscalar x hx).2) hD4 hH
  refine ⟨classicalL2Witness hΩ (hN.of_le (by norm_num)) h0 h1,
    classicalSecondL2Witness hΩ hN h1 h2,?_⟩
  have hh:=classicalSecondL2Witness_size_le hΩ hN h0 h1 h2
  nlinarith only [hh,h0b,h1b,h2b]

end RadialPower.Residual.Spatial
