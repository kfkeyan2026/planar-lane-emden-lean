import PaperGreenDistribution
import LinearAELinearLpMap

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Metric Filter PlanarPDE PlanarPDE.NormalizedBoundary
open RadialPower.ProjectedLinear.SmoothLp
open scoped ENNReal Topology ContDiff
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
local notation "μ" => volume.restrict D.region
variable {p q : ℝ} (hp : 2≤p) (hq : 2≤q)
local notation "r" => ENNReal.ofReal ((p+1)/p)
local notation "s" => ENNReal.ofReal (q+1)

theorem potential_congr {f g : P→ℝ} (he : f =ᵐ[μ] g) (x : P) :
    potential D hg f x = potential D hg g x :=
  integral_congr_ae (he.mono fun y h=>congrArg (fun a=>K D hg (x,y)*a) h)

include hp hq in
private theorem pMem (f : Lp ℝ r μ) : MemLp (potential D hg f) s μ :=
  (potential_norm D hg hp hq (Lp.stronglyMeasurable f).measurable (Lp.memLp f)).1

include hp in
private theorem pAdd (f g : Lp ℝ r μ) :
    potential D hg (f+g : Lp ℝ r μ) =ᵐ[μ] potential D hg f + potential D hg g := by
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  rw [potential_congr D hg (Lp.coeFn_add f g) x]
  have hi (a : Lp ℝ r μ) := (potential_estimate D hg hp (Lp.stronglyMeasurable a).measurable
    (Lp.memLp a) hx).1
  simp only [potential,Pi.add_apply,mul_add,integral_add (hi f) (hi g)]

private theorem pSmul (a : ℝ) (f : Lp ℝ r μ) :
    potential D hg (a • f : Lp ℝ r μ) =ᵐ[μ] a • potential D hg f := by
  apply Eventually.of_forall
  intro x
  rw [potential_congr D hg (Lp.coeFn_smul a f) x]
  simp only [potential,Pi.smul_apply,smul_eq_mul,←integral_const_mul]
  exact integral_congr_ae (.of_forall (fun y=>by ring))

def linearPot : Lp ℝ r μ →ₗ[ℝ] Lp ℝ s μ :=
  aeFunctionLinearMap μ s (fun f : Lp ℝ r μ=>potential D hg f)
    (pMem D hg hp hq) (pAdd D hg hp) (pSmul D hg)

def gammaConstant (D : PlanarPDE.Domain) (p q : ℝ) :=
  let h := 1/(1/(p+1)+1/(q+1))
  (Real.pi*(radius D)^2*Real.Gamma (h+1))^(1/h)/(4*Real.pi)

theorem sharp_norm (f : Lp ℝ r μ) :
    ‖linearPot D hg hp hq f‖ ≤ gammaConstant D p q * ‖f‖ := by
  have hs := potential_norm D hg hp hq (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
  rw [linearPot,aeFunctionLinearMap_norm,Lp.norm_def,toReal_eLpNorm hs.1.aestronglyMeasurable,
    toReal_eLpNorm (Lp.memLp f).aestronglyMeasurable]
  exact hs.2

def operator [Fact (1 ≤ r)] [Fact (1 ≤ s)] : Lp ℝ r μ →L[ℝ] Lp ℝ s μ :=
  (linearPot D hg hp hq).mkContinuous (gammaConstant D p q) (sharp_norm D hg hp hq)

theorem operator_ae [Fact (1 ≤ r)] [Fact (1 ≤ s)] (f : Lp ℝ r μ) :
    ((operator D hg hp hq f : Lp ℝ s μ) : P→ℝ) =ᵐ[μ] potential D hg f :=
  (pMem D hg hp hq f).coeFn_toLp

theorem operator_injective [Fact (1 ≤ r)] [Fact (1 ≤ s)] :
    Function.Injective (operator D hg hp hq) := by
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hzero
  change operator D hg hp hq f = 0 at hzero
  have hz := (operator_ae D hg hp hq f).symm
  rw [hzero] at hz
  have hpot := hz.trans (Lp.coeFn_zero ℝ s μ)
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero ℝ r μ).symm
  change ∀ᵐx ∂μ,f x=0
  rw [ae_restrict_iff' D.isOpen.measurableSet]
  apply D.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  · exact locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp f).locallyIntegrable Fact.out)
  · intro φ hφ hc hsub
    have hout (x : P) (hx : x∉D.region) : φ x • f x=0 := by
      rw [image_eq_zero_of_notMem_tsupport (fun h=>hx (hsub h)),zero_smul]
    rw [←setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    simp only [smul_eq_mul]
    rw [←distribution D hg (Lp.stronglyMeasurable f).measurable ((Lp.memLp f).integrable Fact.out)
      (hφ.of_le (by norm_cast)) hc hsub]
    apply integral_eq_zero_of_ae
    filter_upwards [hpot] with x hx
    simp only [hx,Pi.zero_apply,zero_mul]

end PlanarArxiv.GreenOperator
