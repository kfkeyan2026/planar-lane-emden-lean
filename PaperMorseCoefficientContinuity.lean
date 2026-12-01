import PaperGroundStatePhysicalConclusion
import NonlinearBCFAugmentedMap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectedLinear RadialPower.NonlinearFixedPoint
local notation "E" => PlanarPDE.Plane
variable (D:Domain)
local notation "μ" => volume.restrict D.region
local instance : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr
  (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
local instance : CompactSpace (closure D.region):=isCompact_iff_compactSpace.mp D.compact

/-- Actual energy potential operator for arbitrary continuous closure
coefficients, through multiplication on the domain L² space. -/
def closedWeight (f:closure D.region→ᵇℝ):Energy D.isOpen→L[ℝ]Energy D.isOpen:=
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  j.adjoint.comp (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2
    (closedDatumLpOperator D.isOpen ∞ f)).comp j)

theorem closedWeight_continuous:Continuous (closedWeight D):=by
  unfold closedWeight
  fun_prop

theorem closedWeight_eq_squared (f:closure D.region→ᵇℝ) (b:E→ℝ) (hb:MemLp b ∞ μ)
    (he:∀x,∀hx:x∈D.region,f ⟨x,subset_closure hx⟩=b x^2):
    let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
    let S:=(mulL2 μ b hb).comp j
    closedWeight D f=S.adjoint.comp S:=by
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  let M:=mulL2 μ b hb
  have hM:M.adjoint=M:=mulL2_adjoint μ b hb
  apply ContinuousLinearMap.ext
  intro g
  change j.adjoint ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2
    (closedDatumLpOperator D.isOpen ∞ f) (j g))=(M.comp j).adjoint ((M.comp j) g)
  rw[adjoint_comp,hM]
  apply congrArg j.adjoint
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_holder (r:=2) (ContinuousLinearMap.mul ℝ ℝ)
    (closedDatumLpOperator D.isOpen ∞ f) (j g),closedDatumLpOperator_coeFn D.isOpen ∞ f,
    mulL2_ae μ b hb (M (j g)),mulL2_ae μ b hb (j g),ae_restrict_mem D.isOpen.measurableSet]
    with x hl hf hr hm hx
  change ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2
    (closedDatumLpOperator D.isOpen ∞ f) (j g)) x=M (M (j g)) x
  change M (M (j g)) x=b x*M (j g) x at hr
  change M (j g) x=b x*j g x at hm
  change ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2
    (closedDatumLpOperator D.isOpen ∞ f) (j g)) x=_ at hl
  rw[hl,hr,hm]
  simp only[ContinuousLinearMap.mul_apply',hf,closedDatumExtension_apply _ x (subset_closure hx),he x hx]
  ring

/-- The Nemytskii coefficient is jointly continuous in the exponent and
the closure sup-norm field, including zeros of the field. -/
theorem coefficient_family_continuous {X Y:Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (p:X→ℝ) (hp:∀t,1<p t)
    (U:X→Y→ᵇℝ) (hpc:Continuous p) (hU:Continuous U):
    Continuous (fun t=>bcfPowerCoefficient (p t) (hp t) (U t)):=by
  have hval:Continuous (fun z:X×Y=>U z.1 z.2):=
    continuous_eval.comp ((hU.comp continuous_fst).prodMk continuous_snd)
  have hpow:Continuous (fun z:X×Y=>(max (U z.1 z.2) 0)^(p z.1-1)):=
    (hval.max continuous_const).rpow ((hpc.comp continuous_fst).sub continuous_const)
      (fun z=>Or.inr (by have hh:=hp z.1;linarith))
  have hj:Continuous (fun z:X×Y=>p z.1*(max (U z.1 z.2) 0)^(p z.1-1)):=
    (hpc.comp continuous_fst).mul hpow
  have hc:Continuous (fun t=>(bcfPowerCoefficient (p t) (hp t) (U t)).toContinuousMap):=by
    apply ContinuousMap.continuous_of_continuous_uncurry
    convert hj using 1
    funext z
    exact bcfPowerCoefficient_apply (p z.1) (hp z.1) (U z.1) z.2
  exact (ContinuousMap.isUniformInducing_equivBoundedOfCompact Y ℝ).uniformContinuous.continuous.comp hc

def solutionCoefficientV {p q:ℝ} (Z:Solution D p q) (hp:2≤p):closure D.region→ᵇℝ:=
  bcfPowerCoefficient p (by linarith)
    (closedContinuousDatum (D.compact.isBounded.subset subset_closure) Z.v Z.continuous_v)
def solutionCoefficientU {p q:ℝ} (Z:Solution D p q) (hq:2≤q):closure D.region→ᵇℝ:=
  bcfPowerCoefficient q (by linarith)
    (closedContinuousDatum (D.compact.isBounded.subset subset_closure) Z.u Z.continuous_u)

theorem weightV_eq_closedCoefficient {p q:ℝ} (Z:Solution D p q) (hp:2≤p):
    weightV D Z hp=closedWeight D (solutionCoefficientV D Z hp):=by
  symm
  apply closedWeight_eq_squared
  intro x hx
  rw[solutionCoefficientV,bcfPowerCoefficient_apply]
  change p*(max (Z.v x) 0)^(p-1)=rootPower p (Z.v x)^2
  rw[max_eq_left (Z.positive_v x hx).le,rootPower_sq (by linarith) (Z.positive_v x hx)]

theorem weightU_eq_closedCoefficient {p q:ℝ} (Z:Solution D p q) (hq:2≤q):
    weightU D Z hq=closedWeight D (solutionCoefficientU D Z hq):=by
  symm
  apply closedWeight_eq_squared
  intro x hx
  rw[solutionCoefficientU,bcfPowerCoefficient_apply]
  change q*(max (Z.u x) 0)^(q-1)=rootPower q (Z.u x)^2
  rw[max_eq_left (Z.positive_u x hx).le,rootPower_sq (by linarith) (Z.positive_u x hx)]

end PlanarArxiv.GroundStateEnergy
