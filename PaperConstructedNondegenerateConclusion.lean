import ConstructedNondegenerateMatrix
import ConstructedNondegenerateConclusion
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperConstructedNondegenerateClassicalKernel

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.Nondegenerate
open scoped NNReal
namespace PlanarArxiv.Construction
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Literal conclusions of the original constructed-solution nondegeneracy
theorem: arbitrary H01 weak kernel, classical kernel, and actual local isolation. -/
structure OriginalDirichletNondegenerate (Ω:Set E) (p q:ℝ) (U V:E→ℝ) : Prop where
  weak_kernel:∀f g:E→ℝ,IsH01Poisson Ω (fun x=>p*(V x)^(p-1)*g x) f →
    IsH01Poisson Ω (fun x=>q*(U x)^(q-1)*f x) g →
    f=ᵐ[volume.restrict Ω]0 ∧g=ᵐ[volume.restrict Ω]0
  classical_kernel:∀f g:E→ℝ,ContDiffOn ℝ 2 f Ω → ContDiffOn ℝ 2 g Ω →
    ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
    EqOn f (fun _=>0) (frontier Ω) → EqOn g (fun _=>0) (frontier Ω) →
    (∀x∈Ω,-Laplacian.laplacian f x=p*(V x)^(p-1)*g x ∧
      -Laplacian.laplacian g x=q*(U x)^(q-1)*f x) →
    EqOn f (fun _=>0) (closure Ω) ∧EqOn g (fun _=>0) (closure Ω)
  isolation:∃r:ℝ,0<r ∧∀u v:E→ℝ,ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
    (∀x∈closure Ω,|u x-U x|+|v x-V x|≤r) →
    IsH01Poisson Ω (fun x=>(max (v x) 0)^p) u →
    IsH01Poisson Ω (fun x=>(max (u x) 0)^q) v →
    EqOn u U (closure Ω) ∧EqOn v V (closure Ω)

/-- Complete physical conclusion from the actual BCF kernel calculation.
The actual Dirichlet graph and compactness supply Fredholm and IFT internally. -/
theorem physical_conclusion_of_bcf_kernel {Ω:Set E} [CompactSpace (closure Ω)]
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
    (hPU:IsH01Poisson Ω (fun x=>(max (V x) 0)^p) U)
    (hPV:IsH01Poisson Ω (fun x=>(max (U x) 0)^q) V)
    (hker:∀w:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      w.1=G (bcfPowerCoefficient p hp a.2*w.2) →
      w.2=G (bcfPowerCoefficient q hq a.1*w.1) → w=0) :
    OriginalDirichletNondegenerate Ω p q U V := by
  refine ⟨?_,?_,?_⟩
  · intro f g hf hg
    exact physical_weak_kernel_zero hΩ hb p q hp hq G hGc hG a U V ha
      (fun x hx=>⟨(hpos x hx).1.le,(hpos x hx).2.le⟩) hker hf hg
  · intro f g hf2 hg2 hfc hgc hf0 hg0 he
    exact physical_classical_kernel_zero hΩ hb hgraph p q hp hq G hGc hG a U V ha
      hUc hVc hU1 hV1 hpos hker hf2 hg2 hfc hgc hf0 hg0 he
  · obtain ⟨r,hr,hiso⟩:=physical_positive_part_solution_isolated hb p q hp hq G hGc hG
      a U V ha hUc hVc hPU hPV hker
    refine ⟨r/2,half_pos hr,?_⟩
    intro u v hu hv hclose hpu hpv
    apply hiso u v hu hv ?_ hpu hpv
    have hn1:‖closedContinuousDatum hb u hu-a.1‖≤r/2:=by
      apply (BoundedContinuousFunction.norm_le (half_pos hr).le).mpr
      intro x
      change |u x-a.1 x|≤r/2
      rw [(ha x).1]
      exact (le_add_of_nonneg_right (abs_nonneg (v x-V x))).trans (hclose x x.property)
    have hn2:‖closedContinuousDatum hb v hv-a.2‖≤r/2:=by
      apply (BoundedContinuousFunction.norm_le (half_pos hr).le).mpr
      intro x
      change |v x-a.2 x|≤r/2
      rw [(ha x).2]
      exact (le_add_of_nonneg_left (abs_nonneg (u x-U x))).trans (hclose x x.property)
    have hn:‖(closedContinuousDatum hb u hu,closedContinuousDatum hb v hv)-a‖≤r/2:=
      max_le hn1 hn2
    exact hn.trans_lt (half_lt_self hr)

end PlanarArxiv.Construction
