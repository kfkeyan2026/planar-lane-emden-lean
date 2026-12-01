import LinearSmoothCompactLp

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace RadialPower.ProjectedLinear.SmoothLp

variable {D Z:Type*} [AddCommGroup D] [Module ℝ D] [MeasurableSpace Z]
variable (μ:Measure Z) (p:ℝ≥0∞) (T:D→Z→ℝ)
variable (hT:∀f,MemLp (T f) p μ)
variable (hadd:∀f g,T (f+g)=ᵐ[μ]T f+T g)
variable (hsmul:∀(c:ℝ) f,T (c • f)=ᵐ[μ]c • T f)

/-- A genuinely AE-linear family with proved Lp membership determines a
linear map to the actual Lp quotient; pointwise linearity is unnecessary. -/
def aeFunctionLinearMap : D→ₗ[ℝ]Lp ℝ p μ where
  toFun:=fun f=>(hT f).toLp (T f)
  map_add':=by
    intro f g
    rw [←MemLp.toLp_add (hT f) (hT g)]
    exact MemLp.toLp_congr _ _ (hadd f g)
  map_smul':=by
    intro c f
    simp only [RingHom.id_apply]
    rw [←MemLp.toLp_const_smul c (hT f)]
    exact MemLp.toLp_congr _ _ (hsmul c f)

theorem aeFunctionLinearMap_coeFn (f:D) :
    (aeFunctionLinearMap μ p T hT hadd hsmul f:Z→ℝ)=ᵐ[μ]T f :=
  (hT f).coeFn_toLp

theorem aeFunctionLinearMap_norm (f:D) :
    ‖aeFunctionLinearMap μ p T hT hadd hsmul f‖=(eLpNorm (T f) p μ).toReal :=
  Lp.norm_toLp (T f) (hT f)

theorem aeFunctionLinearMap_eq_toLp (f:D) :
    aeFunctionLinearMap μ p T hT hadd hsmul f=(hT f).toLp (T f) := rfl

end RadialPower.ProjectedLinear.SmoothLp
