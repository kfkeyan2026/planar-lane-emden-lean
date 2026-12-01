import PaperCompactSquareRoot
import PaperGroundStateGreenIdentification
import PaperClosedGreenOperator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary GreenOperator GroundStateIndex
open RadialPower.ProjectedLinear
variable (D:Domain)
local notation "μ" => volume.restrict D.region
local notation "r₀" => ENNReal.ofReal (((2:ℝ)+1)/2)
local instance : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr
  (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
local instance : Fact (1≤r₀):=⟨by norm_num⟩
local instance : Fact (1≤(6:ℝ≥0∞)):=⟨by norm_num⟩
local instance : ENNReal.HolderTriple 6 2 r₀:=⟨by
  norm_num [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<2)]
  apply (ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)).mp
  norm_num [ENNReal.toReal_add,ENNReal.toReal_inv,ENNReal.toReal_div]⟩

/-- Actual finite-measure inclusion L² to L^(3/2), implemented through
multiplication by the constant one in L6. -/
def l2ToSource:Lp ℝ 2 μ→L[ℝ]Lp ℝ r₀ μ:=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 6 2 r₀
    ((memLp_const (1:ℝ)).toLp (fun _:Plane=>(1:ℝ)))

theorem l2ToSource_ae (f:Lp ℝ 2 μ):l2ToSource D f=ᵐ[μ]f:=by
  filter_upwards [ContinuousLinearMap.coeFn_holder (r:=r₀) (ContinuousLinearMap.mul ℝ ℝ)
    ((memLp_const (1:ℝ) :MemLp (fun _:Plane=>(1:ℝ)) 6 μ).toLp (fun _=>1)) f,
    (memLp_const (1:ℝ) :MemLp (fun _:Plane=>(1:ℝ)) 6 μ).coeFn_toLp] with x hx he
  simp only[ContinuousLinearMap.mul_apply',he,one_mul] at hx
  convert! hx using 1

/-- The compact Green row operator is the energy Riesz inverse j j*. -/
theorem energyInverse_compact
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x):
    IsCompactOperator ((valueMap (by norm_num) D.isOpen
      (D.compact.isBounded.subset subset_closure)).comp
      (valueMap (by norm_num) D.isOpen
        (D.compact.isBounded.subset subset_closure)).adjoint):=by
  let G:=(closedDatumLpOperator D.isOpen 2).comp ((lpClosedOperator D hg).comp (l2ToSource D))
  have hc:IsCompactOperator G:=by
    convert! ((lpClosedOperator_compact D hg).comp_clm (l2ToSource D)).clm_comp
      (closedDatumLpOperator D.isOpen 2) using 1
  have he:G=(valueMap (by norm_num) D.isOpen
      (D.compact.isBounded.subset subset_closure)).comp
      (valueMap (by norm_num) D.isOpen
        (D.compact.isBounded.subset subset_closure)).adjoint:=by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    apply EventuallyEq.trans ?_ (green_eq_energyInverse D hg f)
    filter_upwards [closedDatumLpOperator_coeFn D.isOpen 2 (lpClosedOperator D hg (l2ToSource D f)),
      ae_restrict_mem D.isOpen.measurableSet] with x hx ho
    calc
      G f x=closedDatumExtension (lpClosedOperator D hg (l2ToSource D f)) x:=hx
      _=lpClosedOperator D hg (l2ToSource D f) ⟨x,subset_closure ho⟩:=
        closedDatumExtension_apply _ x (subset_closure ho)
      _=potential D hg (l2ToSource D f) x:=lpClosedOperator_apply D hg _ _
      _=potential D hg f x:=potential_congr D hg (l2ToSource_ae D f) x
  rwa[he] at hc

/-- Rellich compactness of the actual H01 energy inclusion follows from
compact Green rows and the Hilbert square criterion. -/
theorem valueMap_compact
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x):
    IsCompactOperator (valueMap (by norm_num) D.isOpen
      (D.compact.isBounded.subset subset_closure)):=by
  let j:=valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
  have hja:IsCompactOperator j.adjoint:=by
    apply compact_of_adjoint_comp
    simpa only[adjoint_adjoint] using energyInverse_compact D hg
  simpa only[adjoint_adjoint] using compact_adjoint j.adjoint hja

end PlanarArxiv.GroundStateEnergy
