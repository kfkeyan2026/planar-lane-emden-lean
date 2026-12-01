import SignedGreenRegularWeakIntegral
import SignedGreenDomainKernelC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionWeak ProjectionSpatial ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The genuine zero trace of the canonical regular part relative to a common
smooth logarithmic lifting survives the actual weighted integral. -/
theorem original_regularPart_integral_trace {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E → ℝ) (hχ : Continuous χ) (hs : tsupport χ⊆Ω)
    {d : ℝ} (hd : 0<d) (hball : ∀y∈tsupport χ,Metric.ball y d⊆Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω) :
    DeGiorgi.MemH01 (fun x=>∫y in Ω,
      (χ y*regularPartJoint hΩ hb hgraph (x,y)-χ y*logBoundaryDatum y d hd x)*f y) Ω := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let μ := closedDomainMeasure Ω
  let : IsFiniteMeasure μ := by dsimp [μ,closedDomainMeasure]; infer_instance
  let F := fun x y=>χ y*regularPartJoint hΩ hb hgraph (x,y)-χ y*logBoundaryDatum y d hd x
  let D := fun x y=>χ y • regularPartSpatialDerivative hΩ hb hgraph (x,y)-
    χ y • fderiv ℝ (logBoundaryDatum y d hd) x
  have hc : Continuous (fun z : closure Ω × closure Ω=>((z.1 : E),(z.2 : E))) :=
    (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)
  have hlog := (logBoundaryDatum_joint_contDiff hd 1).continuous.comp hc
  have hlogD := (logBoundaryDatum_spatial_derivative_joint_continuous hd).comp hc
  have hχp : Continuous (fun z : closure Ω × closure Ω=>χ z.2) :=
    hχ.comp (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous (fun z : closure Ω × closure Ω=>F z.1 z.2) :=
    (localized_regularPart_continuous hΩ hb hgraph Subset.rfl χ hχ hs).sub (hχp.mul hlog)
  have hD : Continuous (fun z : closure Ω × closure Ω=>D z.1 z.2) :=
    (localized_regularDerivative_continuous hΩ hb hgraph Subset.rfl χ hχ hs).sub (hχp.smul hlogD)
  have hFD : ∀x∈closure Ω,∀y∈closure Ω,
      HasFDerivWithinAt (fun z=>F z y) (D x y) (closure Ω) x := by
    intro x hx y _hy
    exact (localized_regularPart_hasFDerivWithinAt hΩ hb hgraph χ hs hx y).sub
      (((logBoundaryDatum_contDiff y hd 1).differentiable (by norm_num) x).hasFDerivAt
        |>.const_smul (χ y) |>.hasFDerivWithinAt)
  let P := fun x=>∫y in Ω,F x y*f y
  have hP : ContDiffOn ℝ 1 P (closure Ω) :=
    original_kernel_integral_contDiffOn hΩ hb hgraph F D hF hD hFD hf
  let w := closedClassicalWitness hΩ hb (finite_C4_uniqueDiffOn_closure hΩ hb hgraph) hP
  let K : closure Ω → C(closure Ω,ℝ) := fun y=>
    ⟨fun x=>F x y,hF.comp (continuous_id.prodMk continuous_const)⟩
  let G : closure Ω → C(closure Ω,E) := fun y=>
    ⟨fun x=>coordinateGradient (D x y),coordinateGradient_continuous.comp
      (hD.comp (continuous_id.prodMk continuous_const))⟩
  have hKi : Integrable (fun y : closure Ω=>f y • K y) μ :=
    weighted_continuous_kernel_integrable μ ((closedDomain_integrable_iff Ω f).mpr hf) K
      (hF.comp continuous_swap)
  have hGi : Integrable (fun y : closure Ω=>f y • G y) μ :=
    weighted_continuous_kernel_integrable μ ((closedDomain_integrable_iff Ω f).mpr hf) G
      (coordinateGradient_continuous.comp (hD.comp continuous_swap))
  apply memH01_integral_continuous_pairs hΩ hb hKi hGi (w := w)
  · apply Eventually.of_forall
    intro y
    by_cases hz : χ y=0
    · have hzero : DeGiorgi.MemH01 (fun _ : E=>(0:ℝ)) Ω :=
        DeGiorgi.memW01p_of_contDiff_hasCompactSupport_subset hΩ contDiff_const
          (by change HasCompactSupport (0:E→ℝ); exact HasCompactSupport.zero)
          (by change tsupport (0:E→ℝ)⊆Ω; simp)
      refine ⟨fun _=>0,hzero,contDiffWitness hΩ hb contDiff_const,?_,?_⟩
      · intro x hx
        simp [K,F,hz]
      · intro x hx
        ext i
        simp [G,D,hz,coordinateGradient,contDiffWitness,DeGiorgi.smoothGradField]
    · have hys := subset_tsupport χ hz
      have hy := hs hys
      let R := fun x=>regularPartJoint hΩ hb hgraph (x,y)
      have hR : ContDiffOn ℝ 1 R (closure Ω) := by
        have heR : R=greenRegularPart hΩ hb hgraph y hy :=
          funext (regularPartJoint_eq_greenRegularPart hΩ hb hgraph hy)
        rw [heR]
        exact (greenRegularPart_spec hΩ hb hgraph y hy).1.of_le (by norm_num)
      let wr := closedClassicalWitness hΩ hb (finite_C4_uniqueDiffOn_closure hΩ hb hgraph) hR
      let wg := contDiffWitness hΩ hb (logBoundaryDatum_contDiff y hd 1)
      have ht := (regularPartJoint_actual_weak_trace hΩ hb hgraph hy
        (logBoundaryDatum_contDiff y hd 4)
        (logBoundaryDatum_eq_on_boundary hΩ hd (hball y hys))).2
      refine ⟨fun x=>(f y*χ y)*(R x-logBoundaryDatum y d hd x),ht.smul (f y*χ y),
        (differenceWitness wr wg).smul (f y*χ y),?_,?_⟩
      · intro x hx
        change (f y*χ y)*(R x-logBoundaryDatum y d hd x)=
          f y*(χ y*R x-χ y*logBoundaryDatum y d hd x)
        ring
      · intro x hx
        ext i
        change (f y*χ y)*(fderiv ℝ R x (EuclideanSpace.single i 1)-
          fderiv ℝ (logBoundaryDatum y d hd) x (EuclideanSpace.single i 1))=
          f y*(χ y*fderivWithin ℝ R (closure Ω) x (EuclideanSpace.single i 1)-
            χ y*fderiv ℝ (logBoundaryDatum y d hd) x (EuclideanSpace.single i 1))
        rw [fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]
        ring
  · intro x hx
    change (∫y in Ω,F x y*f y)=∫y : closure Ω,f y*F x y ∂μ
    rw [show (fun y : closure Ω=>f y*F x y)=(fun y : closure Ω=>F x y*f y) from
      funext fun y=>mul_comm _ _]
    exact (closedDomain_integral Ω (fun y=>F x y*f y)).symm
  · intro x hx
    have hder := original_kernel_integral_hasFDerivWithinAt hΩ hb hgraph F D hF hD hFD hf (subset_closure hx)
    have hda := hder.hasFDerivAt (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
    have hiD := operator_kernel_integrable μ ((closedDomain_integrable_iff Ω f).mpr hf)
      (fun z : closure Ω × closure Ω=>D z.1 z.2) hD ⟨x,subset_closure hx⟩
    have hiG := (ContinuousMap.evalCLM (R := ℝ) ⟨x,subset_closure hx⟩).integrable_comp hGi
    change coordinateGradient (fderiv ℝ P x)=_
    rw [hda.fderiv,← closedDomain_operator_integral Ω (fun y=>f y • D x y)]
    have heG : (fun y : closure Ω=>coordinateGradient (f y • D x y))=
        (fun y : closure Ω=>(f y • G y) ⟨x,subset_closure hx⟩) := by
      funext y
      ext i
      rfl
    change Integrable (fun y : closure Ω=>(f y • G y) ⟨x,subset_closure hx⟩) μ at hiG
    rw [← heG] at hiG ⊢
    exact coordinateGradient_integral hiD hiG

end RadialPower.SignedGreen

