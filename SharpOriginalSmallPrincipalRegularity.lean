import SharpOddDiskWeakJets
import SharpH2SmallPrincipalComparison
import SharpSmallPrincipalDiskInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option warningAsError true

noncomputable section

open MeasureTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace RadialPower.SharpSchauder

open ProjectionWeak
open ProjectionBoundaryRegularity
open ProjectionBoundaryRegularity.ClassicalBridge
open ProjectionBoundaryGeometry
open SignedGreen
open DifferentialGeometry.Analysis
open DifferentialGeometry.Analysis.Schauder

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem original_evenZeroReflection_measurable
    {α : ℝ≥0} (hα : 0 < α) (f : FlatHolderData α 1) :
    Measurable (evenZeroReflection (fun z => f.1 z)) := by
  have hf : Continuous (fun z : ℂ => f.1 z) :=
    (supportedHolder_holderWith f).continuous hα
  have hp : MeasurableSet {z : ℂ | 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_im).measurableSet
  have hn : MeasurableSet {z : ℂ | z.im < 0} :=
    (isOpen_lt Complex.continuous_im continuous_const).measurableSet
  change Measurable
    (fun z : ℂ =>
      if 0 < z.im then f.1 z
      else if z.im < 0 then f.1 (Complex.conjLIE z) else 0)
  exact hf.measurable.ite hp
    ((hf.comp Complex.conjLIE.continuous).measurable.ite hn
      measurable_const)

private theorem original_evenZeroReflection_bound
    {α : ℝ≥0} (f : FlatHolderData α 1) (z : ℂ) :
    |evenZeroReflection (fun w => f.1 w) z| ≤ ‖f‖ := by
  have hf : |f.1 z| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_supportedHolder_apply_le f z
  have hc : |f.1 (Complex.conjLIE z)| ≤ ‖f‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_supportedHolder_apply_le f (Complex.conjLIE z)
  by_cases hp : 0 < z.im
  · simpa [evenZeroReflection, hp] using hf
  · by_cases hn : z.im < 0
    · simpa [evenZeroReflection, hp, hn] using hc
    · simp [evenZeroReflection, hp, hn]

theorem original_small_principal_disk_regularity
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (a b g : FlatHolderData α 1),
        ‖a‖ + ‖b‖ ≤ ε →
        ∀ (v : E → ℝ)
          (w : DeGiorgi.MemW1pWitness 2 v (ball (0 : E) 3))
          (wd : ∀ j : Fin 2,
            DeGiorgi.MemW1pWitness 2
              (fun x => w.weakGrad x j) (ball (0 : E) 3)),
          ContinuousOn v (closedBall (0 : E) 3) →
          IsH01Poisson (ball (0 : E) 3)
            (fun x =>
              oddReflection (fun z => g.1 z) (planeComplex x) +
                oddReflection (fun z => a.1 z) (planeComplex x) *
                  (wd 1).weakGrad x 0 +
                evenZeroReflection (fun z => b.1 z) (planeComplex x) *
                  (wd 1).weakGrad x 1) v →
          (∀ x ∈ flatHalfDisk 2,
            ContDiffWithinAt ℝ 2 (v ∘ planeComplex.symm)
              {z : ℂ | 0 ≤ z.im} x) ∧
          (∀ x ∈ flatHalfDisk 2,
            |(v ∘ planeComplex.symm) x| +
                ‖fderivWithin ℝ (v ∘ planeComplex.symm)
                  {z : ℂ | 0 ≤ z.im} x‖ +
                ‖iteratedFDerivWithin ℝ 2 (v ∘ planeComplex.symm)
                  {z : ℂ | 0 ≤ z.im} x‖ ≤
              C * ‖g‖) ∧
          (∀ x ∈ flatHalfDisk 2, ∀ y ∈ flatHalfDisk 2,
            ‖iteratedFDerivWithin ℝ 2 (v ∘ planeComplex.symm)
                {z : ℂ | 0 ≤ z.im} x -
              iteratedFDerivWithin ℝ 2 (v ∘ planeComplex.symm)
                {z : ℂ | 0 ≤ z.im} y‖ ≤
              C * ‖g‖ * ‖x - y‖ ^ (α : ℝ)) := by
  obtain ⟨εN, C, hεN, hC, hN⟩ :=
    actual_small_principal_disk_inverse hα hα1
  obtain ⟨εH, hεH, hunique⟩ :=
    small_principal_H2_solutions_unique
      (Ω := ball (0 : E) 3) isOpen_ball isBounded_ball
      (actual_disk_C4_graph 3 (by norm_num))
  refine ⟨min εN εH, C, lt_min hεN hεH, hC, ?_⟩
  intro a b g hab v w wd hvC hv
  have habN : ‖a‖ + ‖b‖ ≤ εN :=
    hab.trans (min_le_left _ _)
  have habH : ‖a‖ + ‖b‖ ≤ εH :=
    hab.trans (min_le_right _ _)
  have haH : ‖a‖ ≤ εH := by
    linarith [norm_nonneg b]
  have hbH : ‖b‖ ≤ εH := by
    linarith [norm_nonneg a]

  let A : E → ℝ :=
    fun x => oddReflection (fun z => a.1 z) (planeComplex x)
  let B : E → ℝ :=
    fun x => evenZeroReflection (fun z => b.1 z) (planeComplex x)
  let G : E → ℝ :=
    fun x => oddReflection (fun z => g.1 z) (planeComplex x)

  have hAm : AEStronglyMeasurable A
      (volume.restrict (ball (0 : E) 3)) := by
    have hm : MeasurePreserving planeComplex volume volume :=
      Complex.orthonormalBasisOneI.measurePreserving_repr_symm
    have hi := (supportedHolder_odd_source hα a).1
    exact
      (hm.integrable_comp_of_integrable hi).aestronglyMeasurable.restrict
  have hBm : AEStronglyMeasurable B
      (volume.restrict (ball (0 : E) 3)) := by
    exact
      ((original_evenZeroReflection_measurable hα b).comp
        planeComplex.continuous.measurable).aestronglyMeasurable
  have hAB :
      ∀ᵐ x ∂volume.restrict (ball (0 : E) 3),
        |A x| ≤ εH ∧ |B x| ≤ εH := by
    exact Eventually.of_forall fun x =>
      ⟨((supportedHolder_odd_source hα a).2.2.1
          (planeComplex x)).trans haH,
        (original_evenZeroReflection_bound b
          (planeComplex x)).trans hbH⟩

  obtain ⟨U, hU⟩ := hN a b habN
  let f : FlatHolderData α 1 := U g
  let P : E → ℝ :=
    oddDiskDirichletPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f
  let u : ℂ → ℝ :=
    oddDiskComplexPotential hα hα1 (by norm_num : (0 : ℝ) < 3) f
  obtain ⟨_, hPC1, hPsource, _, _, huC2, huBound, huHolder⟩ := hU g
  change ContDiffOn ℝ 1 P (closedBall (0 : E) 3) at hPC1
  change IsH01Poisson (ball (0 : E) 3)
    (oddReflection (actualPrincipalDiskSource a b g u) ∘ planeComplex)
    P at hPsource
  change
    (∀ x ∈ flatHalfDisk 2,
      ContDiffWithinAt ℝ 2 u {z : ℂ | 0 ≤ z.im} x) at huC2
  change
    (∀ x ∈ flatHalfDisk 2,
      |u x| + ‖fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} x‖ +
        ‖iteratedFDerivWithin ℝ 2 u {z : ℂ | 0 ≤ z.im} x‖ ≤
          C * ‖g‖) at huBound
  change
    (∀ x ∈ flatHalfDisk 2, ∀ y ∈ flatHalfDisk 2,
      ‖iteratedFDerivWithin ℝ 2 u {z : ℂ | 0 ≤ z.im} x -
        iteratedFDerivWithin ℝ 2 u {z : ℂ | 0 ≤ z.im} y‖ ≤
          C * ‖g‖ * ‖x - y‖ ^ (α : ℝ)) at huHolder

  obtain ⟨_, _, hH2⟩ :=
    oddDiskDirichletPotential_H2_bound hα hα1 1 3 (by norm_num)
  obtain ⟨wp, hwp⟩ := (hH2 f).1
  let wdp : ∀ j : Fin 2,
      DeGiorgi.MemW1pWitness 2
        (fun x => wp.weakGrad x j) (ball (0 : E) 3) :=
    fun j => (hwp j).someWitness

  have hsource :=
    oddDisk_principal_source_weak_ae hα hα1 f a b g wp wdp
  have hP :
      IsH01Poisson (ball (0 : E) 3)
        (fun x =>
          G x + A x * (wdp 1).weakGrad x 0 +
            B x * (wdp 1).weakGrad x 1) P := by
    refine ⟨hPsource.1, ?_⟩
    intro wt φ hφ wφ
    obtain ⟨hi, he⟩ := hPsource.2 wt φ hφ wφ
    refine ⟨hi.congr ?_, ?_⟩
    · filter_upwards [hsource] with x hx
      exact congrArg (fun t : ℝ => t * φ x) hx
    · have hiEq :
          (∫ x in ball (0 : E) 3,
            (oddReflection (actualPrincipalDiskSource a b g u) ∘
              planeComplex) x * φ x) =
          ∫ x in ball (0 : E) 3,
            (G x + A x * (wdp 1).weakGrad x 0 +
              B x * (wdp 1).weakGrad x 1) * φ x := by
        apply integral_congr_ae
        filter_upwards [hsource] with x hx
        exact congrArg (fun t : ℝ => t * φ x) hx
      rwa [← hiEq]

  have hae : v =ᵐ[volume.restrict (ball (0 : E) 3)] P :=
    hunique v P G A B w wd wp wdp hAm hBm hAB hv hP
  have hPC : ContinuousOn P (closedBall (0 : E) 3) :=
    hPC1.continuousOn
  have hclosure :
      EqOn v P (closedBall (0 : E) 3) := by
    have hc : closure (ball (0 : E) 3) = closedBall (0 : E) 3 :=
      closure_ball (0 : E) (by norm_num : (3 : ℝ) ≠ 0)
    have hvClosure : ContinuousOn v (closure (ball (0 : E) 3)) := by
      rw [hc]
      exact hvC
    have hPClosure : ContinuousOn P (closure (ball (0 : E) 3)) := by
      rw [hc]
      exact hPC
    have he :=
      continuous_weak_representatives_unique_on_closure
        isOpen_ball hvClosure hPClosure hae
        (Filter.EventuallyEq.rfl :
          P =ᵐ[volume.restrict (ball (0 : E) 3)] P)
    rwa [hc] at he

  have hlocal :
      ∀ x ∈ flatHalfDisk 2,
        (v ∘ planeComplex.symm) =ᶠ[𝓝 x] u := by
    intro x hx
    have hx3 : ‖x‖ < (3 : ℝ) :=
      hx.1.trans_lt (by norm_num)
    have hn : {z : ℂ | ‖z‖ < (3 : ℝ)} ∈ 𝓝 x :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hx3
    filter_upwards [hn] with z hz
    change v (planeComplex.symm z) = P (planeComplex.symm z)
    apply hclosure
    apply mem_closedBall_zero_iff.mpr
    simpa only [planeComplex.symm.norm_map] using hz.le

  have hderiv :
      ∀ x ∈ flatHalfDisk 2,
        fderivWithin ℝ (v ∘ planeComplex.symm)
            {z : ℂ | 0 ≤ z.im} x =
          fderivWithin ℝ u {z : ℂ | 0 ≤ z.im} x := by
    intro x hx
    exact (hlocal x hx).fderivWithin_eq_of_nhds (𝕜 := ℝ)
  have hsecond :
      ∀ x ∈ flatHalfDisk 2,
        iteratedFDerivWithin ℝ 2 (v ∘ planeComplex.symm)
            {z : ℂ | 0 ≤ z.im} x =
          iteratedFDerivWithin ℝ 2 u {z : ℂ | 0 ≤ z.im} x := by
    intro x hx
    exact
      ((hlocal x hx).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
        (𝕜 := ℝ) (hlocal x hx).self_of_nhds 2

  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (huC2 x hx).congr_of_eventuallyEq
      ((hlocal x hx).filter_mono nhdsWithin_le_nhds)
      (hlocal x hx).self_of_nhds
  · intro x hx
    rw [(hlocal x hx).self_of_nhds, hderiv x hx, hsecond x hx]
    exact huBound x hx
  · intro x hx y hy
    rw [hsecond x hx, hsecond y hy]
    exact huHolder x hx y hy

end RadialPower.SharpSchauder
