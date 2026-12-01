import ConstructedNondegenerateMatrix
import ConstructedNondegenerateClassicalKernel
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import ConstructedNondegeneratePhysicalConsequences
import LinearPoissonC1Regularity
import ProjectionClassicalHarmonicUniqueness
import ProjectionPoissonAETransfer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Nondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A classical zero-boundary solution with continuous closed-domain source
and C1 interior source is a genuine H01 solution. No boundary C2 premise. -/
theorem classical_C1_source_dirichlet_weak {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {u f:E→ℝ} (hu:ContDiffOn ℝ 2 u Ω) (hc:ContinuousOn u (closure Ω))
    (hz:EqOn u (fun _=>0) (frontier Ω))
    (hf:ContinuousOn f (closure Ω)) (hf1:ContDiffOn ℝ 1 f Ω)
    (he:∀x∈Ω,-Laplacian.laplacian u x=f x) : IsH01Poisson Ω f u := by
  let datum:=closedContinuousDatum hb f hf
  obtain ⟨_,_,_,_,hsolve⟩:=exists_compact_dirichlet_operator hΩ hb hg
  obtain ⟨P,hPC,hPE,hPzero,_,_,_⟩:=hsolve datum
  have hP:IsH01Poisson Ω f P:=isH01Poisson_source_congr hΩ hPE (by
    intro x hx
    rw [closedDatumExtension_apply _ x (subset_closure hx)]
    rfl)
  obtain ⟨hP2,hpoint⟩:=isH01Poisson_C1_interior_classical hΩ hb hP
    (hPC.mono subset_closure) hf1
  have hLap:∀x∈Ω,Laplacian.laplacian (u-P) x=0:=by
    intro x hx
    rw [((hu x hx).contDiffAt (hΩ.mem_nhds hx)).laplacian_sub
      ((hP2 x hx).contDiffAt (hΩ.mem_nhds hx))]
    linarith [he x hx,hpoint x hx]
  have hharm:HarmonicOnNhd (u-P) Ω:=by
    intro x hx
    refine ⟨((hu.sub hP2) x hx).contDiffAt (hΩ.mem_nhds hx),?_⟩
    filter_upwards [hΩ.mem_nhds hx] with y hy
    exact hLap y hy
  have hzeroH:HarmonicOnNhd (fun _:E=>(0:ℝ)) Ω:=by
    intro x hx
    constructor
    · exact contDiffAt_const
    · simp
  have hboundary:EqOn (u-P) (fun _=>0) (frontier Ω):=by
    intro x hx
    change u x-P x=0
    rw [hz hx,hPzero hx,sub_self]
  have hequal:EqOn (u-P) (fun _=>0) (closure Ω):=
    harmonic_unique_on_closure hΩ hb (hc.sub hPC.continuousOn) continuousOn_const
      hharm hzeroH hboundary
  apply hP.congr_ae
  exact (ae_restrict_iff' hΩ.measurableSet).mpr (ae_of_all _ (fun x hx=>by
    have hh:=hequal (subset_closure hx)
    exact (sub_eq_zero.mp hh).symm))

/-- Every classical Dirichlet kernel element, with only interior C2 and
continuity up to the boundary, vanishes pointwise on the entire closure. -/
theorem physical_classical_kernel_zero {Ω:Set E} [CompactSpace (closure Ω)]
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (p q:ℝ) (hp:1<p) (hq:1<q)
    (G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ))
    (hGc:IsCompactOperator G) (hG:ClosedDirichletGraph G)
    (a:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (U V:E→ℝ)
    (ha:∀x:closure Ω,a.1 x=U x ∧a.2 x=V x)
    (hUc:ContinuousOn U (closure Ω)) (hVc:ContinuousOn V (closure Ω))
    (hU1:ContDiffOn ℝ 1 U Ω) (hV1:ContDiffOn ℝ 1 V Ω)
    (hpos:∀x∈Ω,0<U x ∧0<V x)
    (hker:∀w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      w.1=G (bcfPowerCoefficient p hp a.2*w.2) →
      w.2=G (bcfPowerCoefficient q hq a.1*w.1) → w=0)
    {f g:E→ℝ} (hf2:ContDiffOn ℝ 2 f Ω) (hg2:ContDiffOn ℝ 2 g Ω)
    (hfc:ContinuousOn f (closure Ω)) (hgc:ContinuousOn g (closure Ω))
    (hf0:EqOn f (fun _=>0) (frontier Ω)) (hg0:EqOn g (fun _=>0) (frontier Ω))
    (he:∀x∈Ω,-Laplacian.laplacian f x=p*(V x)^(p-1)*g x ∧
      -Laplacian.laplacian g x=q*(U x)^(q-1)*f x) :
    EqOn f (fun _=>0) (closure Ω) ∧EqOn g (fun _=>0) (closure Ω) := by
  have hVpow:ContinuousOn (fun x=>(V x)^(p-1)) (closure Ω):=
    hVc.rpow_const (fun _ _=>Or.inr (by linarith))
  have hUpow:ContinuousOn (fun x=>(U x)^(q-1)) (closure Ω):=
    hUc.rpow_const (fun _ _=>Or.inr (by linarith))
  have hVpow1:ContDiffOn ℝ 1 (fun x=>(V x)^(p-1)) Ω:=
    hV1.rpow_const_of_ne (fun x hx=>(hpos x hx).2.ne')
  have hUpow1:ContDiffOn ℝ 1 (fun x=>(U x)^(q-1)) Ω:=
    hU1.rpow_const_of_ne (fun x hx=>(hpos x hx).1.ne')
  have hfw:=classical_C1_source_dirichlet_weak hΩ hb hgraph hf2 hfc hf0
    ((continuousOn_const.mul hVpow).mul hgc)
    ((contDiffOn_const.mul hVpow1).mul (hg2.of_le (by norm_num))) (fun x hx=>(he x hx).1)
  have hgw:=classical_C1_source_dirichlet_weak hΩ hb hgraph hg2 hgc hg0
    ((continuousOn_const.mul hUpow).mul hfc)
    ((contDiffOn_const.mul hUpow1).mul (hf2.of_le (by norm_num))) (fun x hx=>(he x hx).2)
  exact continuous_kernel_pointwise_zero hΩ hfc hgc
    (physical_weak_kernel_zero hΩ hb p q hp hq G hGc hG a U V ha
      (fun x hx=>⟨(hpos x hx).1.le,(hpos x hx).2.le⟩) hker hfw hgw)

end PlanarArxiv.Construction
