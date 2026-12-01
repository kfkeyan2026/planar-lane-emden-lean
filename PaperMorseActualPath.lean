import PaperMorseCoefficientContinuity
import PaperMorsePathConstancy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear ProjectedSchur

/-- The actual Schur index is constant along a connected norm-continuous
family of original positive solutions. Operator compactness, norm
continuity, and the Schur kernel condition are all derived internally. -/
theorem actual_connected_schur_index (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {X:Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (p q:X→ℝ) (hp:∀t,2≤p t) (hq:∀t,2≤q t)
    (hpc:Continuous p) (hqc:Continuous q) (Z:∀t,Solution D (p t) (q t))
    (hU:Continuous (fun t=>closedContinuousDatum (D.compact.isBounded.subset subset_closure)
      (Z t).u (Z t).continuous_u))
    (hV:Continuous (fun t=>closedContinuousDatum (D.compact.isBounded.subset subset_closure)
      (Z t).v (Z t).continuous_v))
    (hker:∀t,ClassicalNondegenerate D (Z t)):
    ∃d:ℕ,∀t,IsGreatest (PaperRelativeIndex.negativeDimensions
      (physicalQ D (Z t) (hp t) (hq t))) d:=by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  let A:=fun t=>weightV D (Z t) (hp t)
  let B:=fun t=>weightU D (Z t) (hq t)
  let C:=fun t=>(1/2:ℝ) • (A t+B t)
  let Dlt:=fun t=>(1/2:ℝ) • (B t-A t)
  let F:=fun t=>schur (C t) (Dlt t)
  have hA:Continuous A:=by
    have hc:Continuous (fun t=>closedWeight D (solutionCoefficientV D (Z t) (hp t))):=
      (closedWeight_continuous D).comp (coefficient_family_continuous p (fun t=>by have:=hp t;linarith) _ hpc hV)
    exact hc.congr fun t=>(weightV_eq_closedCoefficient D (Z t) (hp t)).symm
  have hB:Continuous B:=by
    have hc:Continuous (fun t=>closedWeight D (solutionCoefficientU D (Z t) (hq t))):=
      (closedWeight_continuous D).comp (coefficient_family_continuous q (fun t=>by have:=hq t;linarith) _ hqc hU)
    exact hc.congr fun t=>(weightU_eq_closedCoefficient D (Z t) (hq t)).symm
  have hC:Continuous C:=by
    exact (hA.add hB).const_smul (1/2:ℝ)
  have hD:Continuous Dlt:=by
    exact (hB.sub hA).const_smul (1/2:ℝ)
  have hpos:∀t x,0≤ inner ℝ (C t x) x:=fun t=>
    average_nonneg _ _ (weights_nonnegative D (Z t) (hp t) (hq t)).1
      (weights_nonnegative D (Z t) (hp t) (hq t)).2
  have hinv:Continuous (fun t=>Ring.inverse (1+C t)):=by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hi:=NormedRing.inverse_continuousAt (positiveEquiv (C t) (hpos t)).toUnit
    rw[positiveEquiv_unit] at hi
    have hc1:ContinuousAt (fun x:X=>1+C x) t:=(continuous_const.add hC).continuousAt
    exact hi.tendsto.comp hc1
  have hF:Continuous F:=(continuous_const.sub hC).add ((hD.clm_comp hinv).clm_comp hD)
  have hc:∀t,IsCompactOperator (F t-(1:Energy D.isOpen→L[ℝ]Energy D.isOpen)):=by
    intro t
    have hh:=weights_compact D (Z t) (hp t) (hq t) hg
    exact schur_correction_compact _ _ ((hh.1.add hh.2).smul (1/2:ℝ))
      ((hh.2.sub hh.1).smul (1/2:ℝ))
  have hs:∀t,IsSelfAdjoint (F t):=by
    intro t
    have hh:=weights_selfAdjoint D (Z t) (hp t) (hq t)
    have hhf:IsSelfAdjoint (1/2:ℝ):=by simp[IsSelfAdjoint]
    exact schur_selfAdjoint _ _ (hhf.smul (hh.1.add hh.2)) (hhf.smul (hh.2.sub hh.1))
  obtain ⟨d,hd⟩:=MorsePath.connected_index_constant F hF hc hs
    (fun t=>actual_schur_kernel_zero D hg (hp t) (hq t) (Z t) (hker t))
  refine ⟨d,?_⟩
  intro t
  have he:physicalQ D (Z t) (hp t) (hq t)=fun s=>inner ℝ (F t s) s:=
    funext (physicalQ_eq_schur D (Z t) (hp t) (hq t))
  rw[he]
  exact hd t

end PlanarArxiv.GroundStateEnergy
