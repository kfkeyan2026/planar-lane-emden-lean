import NonlinearL4Composition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Composition creates genuine W22 witnesses from the actual H2 function and
its L4 gradient. In particular no uniform pointwise gradient bound is needed. -/
theorem scalar_composition_W22_of_L4 {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {F:ℝ→ℝ} {u:E→ℝ} (hF:ContDiff ℝ 2 F) (hu:ContDiffOn ℝ 2 u Ω)
    {K₀ K₁ K₂:ℝ} (hK₀:0 ≤ K₀) (hK₁:0 ≤ K₁) (hK₂:0 ≤ K₂)
    (hscalar:∀x∈Ω,|F (u x)| ≤ K₀ ∧ |deriv F (u x)| ≤ K₁ ∧
      |deriv (deriv F) (u x)| ≤ K₂)
    (hD2:MemLp (fderiv ℝ u) 2 (volume.restrict Ω))
    (hD4:MemLp (fderiv ℝ u) 4 (volume.restrict Ω))
    (hH:MemLp (fun x=>iteratedFDeriv ℝ 2 u x) 2 (volume.restrict Ω)) :
    HasActualW22Bound (fun x=>F (u x)) Ω
      (K₀*(volume Ω).toReal^(1/2:ℝ)+
        4*K₁*lpNorm (fderiv ℝ u) 2 (volume.restrict Ω)+
        4*K₁*lpNorm (fun x=>iteratedFDeriv ℝ 2 u x) 2 (volume.restrict Ω)+
        4*K₂*(lpNorm (fderiv ℝ u) 4 (volume.restrict Ω))^2) := by
  have hN:ContDiffOn ℝ 2 (fun x=>F (u x)) Ω := hF.comp_contDiffOn hu
  obtain ⟨h0,h0b⟩:=bounded_continuous_memLp_lpNorm hΩ hb hN.continuousOn hK₀
    (fun x hx=>(hscalar x hx).1)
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
