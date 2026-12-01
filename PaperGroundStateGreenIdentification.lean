import PaperGroundStateEnergyInverse
import PaperBoundedGreenWeak

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory DeGiorgi
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary GreenOperator

/-- The energy-adjoint inverse is the original Perron Green potential on
the genuine C2 domain for every L² source. No smooth-source restriction. -/
theorem green_eq_energyInverse (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (f:Lp ℝ 2 (volume.restrict D.region)) :
    potential D hg f=ᵐ[volume.restrict D.region]
      valueMap (by norm_num) D.isOpen (D.compact.isBounded.subset subset_closure)
        ((valueMap (by norm_num) D.isOpen
          (D.compact.isBounded.subset subset_closure)).adjoint f) := by
  let μ:=volume.restrict D.region
  let : IsFiniteMeasure μ:=isFiniteMeasure_restrict.mpr
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hf:MemLp f (ENNReal.ofReal (((2:ℝ)+1)/2)) μ:=
    (Lp.memLp f).mono_exponent (by norm_num)
  let k:=hf.toLp f
  have hk:k=ᵐ[μ]f:=hf.coeFn_toLp
  have hP:=L2_source_green_isH01 D hg k hk (Lp.memLp f)
  have he:=funext (potential_congr D hg hk)
  rw[he] at hP
  exact poisson_eq_valueMap_adjoint D.isOpen
    (D.compact.isBounded.subset subset_closure) f hP

end PlanarArxiv.GroundStateEnergy
