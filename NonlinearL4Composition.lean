import NonlinearSpatialIncrementSobolev
import NonlinearNormalizedSpatialSobolev
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The quadratic gradient term of the actual chain rule only needs L4. -/
theorem norm_square_L2_of_L4 {X : Type*} [NormedAddCommGroup X]
    {μ:Measure E} {f:E→X} (hf:MemLp f 4 μ) :
    MemLp (fun x=>‖f x‖^2) 2 μ ∧
      lpNorm (fun x=>‖f x‖^2) 2 μ ≤ (lpNorm f 4 μ)^2 := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add,ENNReal.toReal_inv]⟩
  have hm : MemLp (fun x=>‖f x‖*‖f x‖) 2 μ := hf.norm.mul' hf.norm
  refine ⟨by simpa only [pow_two] using hm,?_⟩
  have he : eLpNorm (fun x=>‖f x‖*‖f x‖) 2 μ ≤ eLpNorm f 4 μ*eLpNorm f 4 μ := by
    simpa only [Pi.smul_def,smul_eq_mul,Pi.mul_def,eLpNorm_norm] using
      (eLpNorm_smul_le_mul_eLpNorm (p:=4) (q:=4) (r:=2)
        hf.aestronglyMeasurable.norm hf.aestronglyMeasurable.norm)
  have hr:=ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hf.eLpNorm_ne_top) he
  rw [ENNReal.toReal_mul,toReal_eLpNorm hm.aestronglyMeasurable,
    toReal_eLpNorm hf.aestronglyMeasurable] at hr
  simpa only [pow_two] using hr

/-- Actual second Frechet derivative of a scalar composition, in operator norm. -/
theorem scalar_composition_second_norm {F:ℝ→ℝ} {u:E→ℝ} {x:E}
    (hF:ContDiff ℝ 2 F) (hu:ContDiffAt ℝ 2 u x) :
    ‖iteratedFDeriv ℝ 2 (fun y=>F (u y)) x‖ ≤
      |deriv F (u x)| *‖iteratedFDeriv ℝ 2 u x‖+
        |deriv (deriv F) (u x)| *‖fderiv ℝ u x‖^2 := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have hv:v=![v 0,v 1] := by funext i; fin_cases i <;> rfl
  have hH : |iteratedFDeriv ℝ 2 u x ![v 0,v 1]| ≤
      ‖iteratedFDeriv ℝ 2 u x‖*‖v 0‖*‖v 1‖ := by
    simpa [Fin.prod_univ_two,mul_assoc] using (iteratedFDeriv ℝ 2 u x).le_opNorm ![v 0,v 1]
  have hD0:= (fderiv ℝ u x).le_opNorm (v 0)
  have hD1:= (fderiv ℝ u x).le_opNorm (v 1)
  simp only [Real.norm_eq_abs] at hD0 hD1
  rw [hv,scalar_composition_second_direction_at hF hu]
  simp only [Real.norm_eq_abs,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  calc
    _ ≤ |deriv F (u x)| *|iteratedFDeriv ℝ 2 u x ![v 0,v 1]|+
      |deriv (deriv F) (u x)| *|fderiv ℝ u x (v 0)| *|fderiv ℝ u x (v 1)| := by
      simpa only [abs_mul] using abs_add_le
        (deriv F (u x)*iteratedFDeriv ℝ 2 u x ![v 0,v 1])
        (deriv (deriv F) (u x)*fderiv ℝ u x (v 0)*fderiv ℝ u x (v 1))
    _ ≤ |deriv F (u x)| *(‖iteratedFDeriv ℝ 2 u x‖*‖v 0‖*‖v 1‖)+
      |deriv (deriv F) (u x)| *(‖fderiv ℝ u x‖*‖v 0‖)*(‖fderiv ℝ u x‖*‖v 1‖) := by
      gcongr
    _ = _ := by ring

/-- Genuine source Hessian integrability from H2 and an L4 gradient,
without an assumed pointwise bound for that gradient. -/
theorem scalar_composition_hessian_L2 {Ω:Set E} (hΩ:IsOpen Ω)
    {F:ℝ→ℝ} {u:E→ℝ} (hF:ContDiff ℝ 2 F) (hu:ContDiffOn ℝ 2 u Ω)
    {K₁ K₂:ℝ} (hK₁:0 ≤ K₁) (hK₂:0 ≤ K₂)
    (hscalar:∀x∈Ω,|deriv F (u x)| ≤ K₁ ∧ |deriv (deriv F) (u x)| ≤ K₂)
    (hD:MemLp (fderiv ℝ u) 4 (volume.restrict Ω))
    (hH:MemLp (fun x=>iteratedFDeriv ℝ 2 u x) 2 (volume.restrict Ω)) :
    MemLp (fun x=>iteratedFDeriv ℝ 2 (fun y=>F (u y)) x) 2 (volume.restrict Ω) ∧
      lpNorm (fun x=>iteratedFDeriv ℝ 2 (fun y=>F (u y)) x) 2 (volume.restrict Ω) ≤
      K₁*lpNorm (fun x=>iteratedFDeriv ℝ 2 u x) 2 (volume.restrict Ω)+
        K₂*(lpNorm (fderiv ℝ u) 4 (volume.restrict Ω))^2 := by
  obtain ⟨hS,hSb⟩:=norm_square_L2_of_L4 hD
  have hN:ContDiffOn ℝ 2 (fun y=>F (u y)) Ω := hF.comp_contDiffOn hu
  have hm:AEStronglyMeasurable (fun x=>iteratedFDeriv ℝ 2 (fun y=>F (u y)) x)
      (volume.restrict Ω) := by
    apply ContinuousOn.aestronglyMeasurable _ hΩ.measurableSet
    intro x hx
    exact (((hN x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_iteratedFDeriv
      (by norm_num)).continuousWithinAt
  have hmaj:= (hH.norm.const_mul K₁).add (hS.const_mul K₂)
  have hpoint:∀ᵐx ∂volume.restrict Ω,
      ‖iteratedFDeriv ℝ 2 (fun y=>F (u y)) x‖ ≤
      K₁*‖iteratedFDeriv ℝ 2 u x‖+K₂*‖fderiv ℝ u x‖^2 := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    refine (scalar_composition_second_norm hF ((hu x hx).contDiffAt (hΩ.mem_nhds hx))).trans ?_
    gcongr
    · exact (hscalar x hx).1
    · exact (hscalar x hx).2
  refine ⟨hmaj.mono' hm hpoint,?_⟩
  have hl:= lpNorm_le_of_ae_norm_le hm hmaj (hpoint.mono fun x hx=>by
    simpa only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (by positivity :
      0 ≤ K₁*‖iteratedFDeriv ℝ 2 u x‖+K₂*‖fderiv ℝ u x‖^2)] using hx)
  refine hl.trans ((lpNorm_add_le (hH.norm.const_mul K₁) (by norm_num)).trans ?_)
  have he (c:ℝ) (hc:0 ≤ c) (f:E→ℝ) :
      lpNorm (fun x=>c*f x) 2 (volume.restrict Ω)=c*lpNorm f 2 (volume.restrict Ω) := by
    simpa only [Pi.smul_def,smul_eq_mul,Real.nnnorm_of_nonneg hc,NNReal.coe_mk] using
      lpNorm_const_smul c f (volume.restrict Ω) (p:=2)
  rw [he K₁ hK₁,he K₂ hK₂,lpNorm_norm hH.aestronglyMeasurable]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hSb hK₂)

end RadialPower.Residual.Spatial
