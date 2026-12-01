import SignedGreenKernelPairs
import SignedGreenRegularPartWeakTrace
import SignedGreenCommonLogLifting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionWeak ProjectionSpatial ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem regularPartJoint_weak_harmonic {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {ξ : E} (hξ : ξ∈Ω) :
    IsWeakHarmonic Ω (fun x=>regularPartJoint hΩ hb hgraph (x,ξ)) := by
  obtain ⟨d,hd,_,hc,he,_,_⟩ := compact_poles_common_log_lifting hΩ
    (isCompact_singleton : IsCompact ({ξ}:Set E)) (by simpa)
  exact (regularPartJoint_actual_weak_trace hΩ hb hgraph hξ (hc ξ (by simp))
    (he ξ (by simp))).1

/-- The actual regular-part integral is weak harmonic for every genuine
H01 test, even when the forcing is only integrable. -/
theorem original_regularPart_integral_weak_harmonic {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (χ : E → ℝ) (hχ : Continuous χ) (hs : tsupport χ⊆Ω)
    {f : E → ℝ} (hf : IntegrableOn f Ω) :
    IsWeakHarmonic Ω
      (fun x=>∫y in Ω,(χ y*regularPartJoint hΩ hb hgraph (x,y))*f y) := by
  let : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hb.isCompact_closure
  let μ := closedDomainMeasure Ω
  let P := fun x=>∫y in Ω,(χ y*regularPartJoint hΩ hb hgraph (x,y))*f y
  have hP : ContDiffOn ℝ 1 P (closure Ω) :=
    original_regularPart_integral_contDiffOn hΩ hb hgraph χ hχ hs hf
  let w := closedClassicalWitness hΩ hb (finite_C4_uniqueDiffOn_closure hΩ hb hgraph) hP
  let D := fun (x : closure Ω) (y : closure Ω)=>χ y • regularPartSpatialDerivative hΩ hb hgraph (x,y)
  have hD : Continuous (fun z : closure Ω × closure Ω=>D z.1 z.2) :=
    localized_regularDerivative_continuous hΩ hb hgraph Subset.rfl χ hχ hs
  let G : closure Ω → C(closure Ω,E) := fun y=>
    ⟨fun x=>coordinateGradient (D x y),coordinateGradient_continuous.comp
      (hD.comp (continuous_id.prodMk continuous_const))⟩
  have hGi : Integrable (fun y : closure Ω=>f y • G y) μ :=
    weighted_continuous_kernel_integrable μ ((closedDomain_integrable_iff Ω f).mpr hf) G
      (coordinateGradient_continuous.comp (hD.comp continuous_swap))
  apply weak_harmonic_integral_continuous_gradient hΩ hb hGi (w := w)
  · apply Eventually.of_forall
    intro y
    by_cases hz : χ y=0
    · refine ⟨fun _=>(0:ℝ),isWeakHarmonic_const hΩ hb 0,
        contDiffWitness hΩ hb contDiff_const,?_⟩
      intro x hx
      ext i
      simp [G,D,hz,coordinateGradient,contDiffWitness,DeGiorgi.smoothGradField]
    · have hy := hs (subset_tsupport χ hz)
      let R := fun x=>regularPartJoint hΩ hb hgraph (x,y)
      have hR : ContDiffOn ℝ 1 R (closure Ω) := by
        have heR : R=greenRegularPart hΩ hb hgraph y hy :=
          funext (regularPartJoint_eq_greenRegularPart hΩ hb hgraph hy)
        rw [heR]
        exact (greenRegularPart_spec hΩ hb hgraph y hy).1.of_le (by norm_num)
      let wr := closedClassicalWitness hΩ hb (finite_C4_uniqueDiffOn_closure hΩ hb hgraph) hR
      refine ⟨fun x=>(f y*χ y)*R x,
        (regularPartJoint_weak_harmonic hΩ hb hgraph hy).smul hΩ (f y*χ y),
        wr.smul (f y*χ y),?_⟩
      intro x hx
      ext i
      change (f y*χ y)*fderiv ℝ R x (EuclideanSpace.single i 1)=
        f y*(χ y*fderivWithin ℝ R (closure Ω) x (EuclideanSpace.single i 1))
      rw [fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]
      ring
  · intro x hx
    have hd := original_regularPart_integral_hasFDerivWithinAt hΩ hb hgraph χ hχ hs hf (subset_closure hx)
    have hda := hd.hasFDerivAt (mem_of_superset (hΩ.mem_nhds hx) subset_closure)
    have hiD := operator_kernel_integrable μ ((closedDomain_integrable_iff Ω f).mpr hf)
      (fun z : closure Ω × closure Ω=>D z.1 z.2) hD ⟨x,subset_closure hx⟩
    have hiG := (ContinuousMap.evalCLM (R := ℝ) ⟨x,subset_closure hx⟩).integrable_comp hGi
    have heD := closedDomain_operator_integral Ω
      (fun y=>f y • (χ y • regularPartSpatialDerivative hΩ hb hgraph (x,y)))
    change coordinateGradient (fderiv ℝ P x)=_
    rw [hda.fderiv,← heD]
    have heG : (fun y : closure Ω=>coordinateGradient (f y • D ⟨x,subset_closure hx⟩ y))=
        (fun y : closure Ω=>(f y • G y) ⟨x,subset_closure hx⟩) := by
      funext y
      ext i
      rfl
    change Integrable (fun y : closure Ω=>(f y • G y) ⟨x,subset_closure hx⟩) μ at hiG
    rw [← heG] at hiG ⊢
    exact coordinateGradient_integral hiD hiG

end RadialPower.SignedGreen
