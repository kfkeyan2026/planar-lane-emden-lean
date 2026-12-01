import ProjectionClassicalConvolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.Dual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Convolution ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryRegularity PartialApproxSupport
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Actual weak partials with continuous representatives determine the true
Frechet derivative. The proof uses local convolution identities and genuine
uniform convergence of the mollified derivatives. -/
theorem hasFDerivAt_of_continuous_weak_partials
    {u : V → ℝ} {G : V → V} {Ω : Set V} (hΩ : IsOpen Ω)
    (hu : Continuous u) (hG : Continuous G)
    (hweak : ∀ j, DeGiorgi.HasWeakPartialDeriv j (fun x => G x j) u Ω)
    {x : V} (hx : x ∈ Ω) : HasFDerivAt u (innerSL ℝ (G x)) x := by
  let ε : ℕ → ℝ := fun n => (shrinkingBump (d := d) n).rOut
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_shrinkingBump_rOut
  let f := fun n => partialMollification u n
  let Gε := fun n y => (WithLp.toLp 2 (fun j => partialMollification (fun z => G z j) n y) : V)
  let D := fun n y => innerSL ℝ (Gε n y)
  have hcomponent (j : Fin d) : Tendsto
      (fun q : ℕ × V => partialMollification (fun z => G z j) q.1 q.2)
      (atTop ×ˢ 𝓝 x) (𝓝 (G x j)) := by
    have hc : Continuous (fun z => G z j) := (PiLp.continuous_apply 2 _ j).comp hG
    exact ContDiffBump.convolution_tendsto_right
      (φ := fun q : ℕ × V => shrinkingBump (d := d) q.1)
      (hεlim.comp tendsto_fst)
      (Eventually.of_forall fun _ => hc.aestronglyMeasurable)
      (hc.continuousAt.tendsto.comp tendsto_snd) tendsto_snd
  have hGε : Tendsto (fun q : ℕ × V => Gε q.1 q.2) (atTop ×ˢ 𝓝 x) (𝓝 (G x)) := by
    exact (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hcomponent)
  have hD : TendstoUniformlyOnFilter D (fun y => innerSL ℝ (G y)) atTop (𝓝 x) := by
    rw [tendstoUniformlyOnFilter_iff_tendsto, tendsto_uniformity_iff_dist_tendsto_zero]
    have hleft : Tendsto (fun q : ℕ × V => innerSL ℝ (G q.2))
        (atTop ×ˢ 𝓝 x) (𝓝 (innerSL ℝ (G x))) :=
      (innerSL ℝ).continuous.continuousAt.tendsto.comp
      (hG.continuousAt.tendsto.comp tendsto_snd)
    have hright := (innerSL ℝ).continuous.continuousAt.tendsto.comp hGε
    simpa only [D,Function.comp_def,dist_self] using hleft.dist hright
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hderiv : ∀ᶠ q : ℕ × V in atTop ×ˢ 𝓝 x, HasFDerivAt (f q.1) (D q.1 q.2) q.2 := by
    have hn : ∀ᶠ n in atTop, ε n < r/2 := hεlim.eventually (gt_mem_nhds (half_pos hr))
    filter_upwards [hn.prod_mk (Metric.ball_mem_nhds x (half_pos hr))] with q hq
    have hb : closedBall q.2 (ε q.1) ⊆ Ω := by
      apply Subset.trans _ hball
      intro y hy
      exact mem_ball.mpr (by
        linarith [mem_closedBall.mp hy,mem_ball.mp hq.2,dist_triangle y q.2 x])
    have hfc : ContDiff ℝ (⊤ : ℕ∞) (f q.1) :=
      (shrinkingBump (d := d) q.1).hasCompactSupport_normed.contDiff_convolution_left
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (shrinkingBump (d := d) q.1).contDiff_normed
        hu.locallyIntegrable
    have hf : Differentiable ℝ (f q.1) := hfc.differentiable (by simp)
    have heq : fderiv ℝ (f q.1) q.2 = D q.1 q.2 := by
      apply ContinuousLinearMap.ext
      intro z
      rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z]
      simp only [map_sum,map_smul]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      simp only [EuclideanSpace.basisFun_apply]
      change fderiv ℝ (partialMollification u q.1) q.2 (EuclideanSpace.single j 1) =
        innerSL ℝ (Gε q.1 q.2) (EuclideanSpace.single j 1)
      rw [partialMollification_fderiv_local hu.locallyIntegrable (hweak j) q.1 q.2 hb]
      simp only [innerSL_apply_apply,EuclideanSpace.inner_single_right,Gε,conj_trivial,one_mul]
    exact heq ▸ (hf q.2).hasFDerivAt
  exact hasFDerivAt_of_tendstoUniformlyOnFilter hD hderiv
    (Eventually.of_forall fun y => ContDiffBump.convolution_tendsto_right_of_continuous
      tendsto_shrinkingBump_rOut hu y)

/-- Actual a.e. representatives of a Sobolev function and its weak gradient
have the same classical derivative in the original open domain. -/
theorem hasFDerivAt_of_continuous_representatives
    {p : ℝ≥0∞} {f u : V → ℝ} {G : V → V} {Ω : Set V} (hΩ : IsOpen Ω)
    (w : DeGiorgi.MemW1pWitness p f Ω) (hu : Continuous u) (hG : Continuous G)
    (huf : f =ᵐ[volume.restrict Ω] u)
    (hGw : w.weakGrad =ᵐ[volume.restrict Ω] G)
    {x : V} (hx : x ∈ Ω) : HasFDerivAt u (innerSL ℝ (G x)) x := by
  apply hasFDerivAt_of_continuous_weak_partials hΩ hu hG _ hx
  intro j φ hφ hc hs
  calc
    _ = ∫ y in Ω, f y*(fderiv ℝ φ y) (EuclideanSpace.single j 1) := by
      apply integral_congr_ae
      filter_upwards [huf] with y hy
      rw [hy]
    _ = -(∫ y in Ω, w.weakGrad y j*φ y) := w.isWeakGrad j φ hφ hc hs
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hGw] with y hy
      rw [hy]

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
