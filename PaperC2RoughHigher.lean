import SignedGreenRoughGraphPoisson
import ProjectionLocalizedGraphH2
import ProjectionHalfPlaneH2Embedding
import ProjectionNestedScalarIdentity
import ProjectionCutoffScalarL2Norm
import LinearLocalizedRoughHigherPoisson
import LinearSmallSlopeGraphHigherWitnessV2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace BigOperators

namespace PlanarArxiv.BoundaryGeometry

open RadialPower RadialPower.ProjectedLinear RadialPower.SignedGreen
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => RadialPower.ProjectionBoundaryRegularity.UpperHalfPlane

private theorem compactContinuous_mul_memLp
    {μ : Measure E} {p : ℝ≥0∞} {a v : E → ℝ}
    (ha : Continuous a) (hac : HasCompactSupport a) (hv : MemLp v p μ) :
    MemLp (fun x => a x * v x) p μ := by
  obtain ⟨M,hM⟩ := ha.bounded_above_of_compact_support hac
  have htop : MemLp a ∞ μ := memLp_top_of_bound ha.aestronglyMeasurable M
    (Eventually.of_forall hM)
  exact hv.mul' htop

private theorem cutoff_pullback_memLp
    {Ω : Set E} (hΩ : IsOpen Ω) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ)
    {η f : E → ℝ} (hη : Continuous η) (hηc : HasCompactSupport η)
    (hdom : ∀ x ∈ tsupport η, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ H)
    {p : ℝ≥0∞} (hf : MemLp f p (volume.restrict Ω)) :
    MemLp (fun x => η x * f (euclideanGraphLift χ x))
      p (volume.restrict H) := by
  let S := euclideanGraphLift χ ⁻¹' Ω
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hS : MeasurableSet S :=
    (hΩ.preimage (euclideanGraphLift_contDiff hχ1).continuous).measurableSet
  have hlocal : MeasurePreserving (euclideanGraphLift χ)
      (volume.restrict S) (volume.restrict Ω) :=
    euclideanGraphLift_restrict_measurePreserving hχ1 hΩ.measurableSet
  have hpull : MemLp (f ∘ euclideanGraphLift χ) p (volume.restrict S) :=
    hf.comp_measurePreserving hlocal
  have hind : MemLp (S.indicator (f ∘ euclideanGraphLift χ)) p volume := by
    apply (memLp_indicator_iff_restrict hS).2
    exact hpull
  have hmul := compactContinuous_mul_memLp hη hηc hind
  have hmulH := hmul.mono_measure
    (Measure.restrict_le_self (s := H) (μ := (volume : Measure E)))
  have hH : IsOpen H := by
    exact isOpen_lt continuous_const (by fun_prop)
  refine hmulH.ae_eq ?_
  filter_upwards [ae_restrict_mem hH.measurableSet] with x hxH
  by_cases hx : x ∈ tsupport η
  · rw [indicator_of_mem ((hdom x hx).2 hxH)]
    rfl
  · simp [image_eq_zero_of_notMem_tsupport hx]

private theorem scalarSource_memLp
    {p : ℝ≥0∞} {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    {η F v : E → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hv : DeGiorgi.MemW1pWitness p v H)
    (hF : MemLp F p (volume.restrict H)) :
    MemLp (cutoffScalarSource
      (fun j x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j)
      F v hv.weakGrad) p (volume.restrict H) := by
  let a : Fin 2 → E → ℝ :=
    fun j x => (graphCoefficientField χ x (DeGiorgi.smoothGradField η x)) j
  have ha (j : Fin 2) : ContDiff ℝ 1 (a j) ∧ HasCompactSupport (a j) :=
    graph_cutoff_coefficient_C1_compact hχ hη hηc j
  have hgrad (j : Fin 2) :
      MemLp (fun x => a j x * hv.weakGrad x j) p (volume.restrict H) :=
    compactContinuous_mul_memLp (ha j).1.continuous (ha j).2
      (hv.weakGrad_component_memLp j)
  have hvalue (j : Fin 2) :
      MemLp (fun x => fderiv ℝ (a j) x (EuclideanSpace.single j 1) * v x)
        p (volume.restrict H) := by
    have hd : Continuous (fderiv ℝ (a j)) :=
      (ha j).1.continuous_fderiv (by norm_num)
    exact compactContinuous_mul_memLp
      (hd.clm_apply continuous_const)
      ((ha j).2.fderiv_apply (𝕜 := ℝ) _) hv.memLp
  have hsum := (hgrad 0).add (hgrad 1)
  have hdouble := hsum.add hsum
  have hsource := (hF.sub hdouble).sub ((hvalue 0).add (hvalue 1))
  refine hsource.ae_eq (ae_of_all _ (fun x => ?_))
  simp only [Pi.sub_apply, Pi.add_apply, cutoffScalarSource]
  change F x -
      ((a 0 x * hv.weakGrad x 0 + a 1 x * hv.weakGrad x 1) +
       (a 0 x * hv.weakGrad x 0 + a 1 x * hv.weakGrad x 1)) -
      (fderiv ℝ (a 0) x (EuclideanSpace.single 0 1) * v x +
       fderiv ℝ (a 1) x (EuclideanSpace.single 1 1) * v x) =
    F x - 2 * (a 0 x * hv.weakGrad x 0 + a 1 x * hv.weakGrad x 1) -
      (fderiv ℝ (a 0) x (EuclideanSpace.single 0 1) * v x +
       fderiv ℝ (a 1) x (EuclideanSpace.single 1 1) * v x)
  ring

/-- Two nested cutoffs give higher second weak derivatives from a rough
Dirichlet Poisson solution on a small-slope `C²` graph patch. -/
theorem nested_cutoff_small_slope_rough_poisson_even
    (n : ℕ) (hn : 2 ≤ n) [Fact (1 ≤ ((2 * n : ℕ) : ℝ≥0∞))] :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ {Ω : Set E}, IsOpen Ω →
      ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ → HasCompactSupport χ →
      (∀ t, |deriv χ t| ≤ δ) →
      ∀ {η₀ η₁ : E → ℝ},
      ContDiff ℝ (⊤ : ℕ∞) η₀ → HasCompactSupport η₀ →
      ContDiff ℝ (⊤ : ℕ∞) η₁ → HasCompactSupport η₁ →
      (∀ x ∈ tsupport η₀, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ H) →
      (∀ x ∈ tsupport η₁, x ∈ euclideanGraphLift χ ⁻¹' Ω ↔ x ∈ H) →
      ∀ {D : Set E}, IsOpen D →
      D ⊆ euclideanGraphLift χ ⁻¹' Ω → D ⊆ H →
      tsupport η₁ ∩ H ⊆ D → EqOn η₀ (fun _ => 1) D →
      ∀ {f P : E → ℝ}, MemLp f 2 (volume.restrict Ω) →
      MemLp f (2 * n : ℕ) (volume.restrict Ω) →
      ProjectionWeak.IsH01Poisson Ω f P →
      ∃ w₁ : DeGiorgi.MemW1pWitness 2
        (fun x => η₁ x *
          (euclideanGraphLift χ ⁻¹' Ω).indicator (P ∘ euclideanGraphLift χ) x) H,
        SecondWitnessAtExponent (2 * n : ℕ) w₁ := by
  obtain ⟨δ, hδ, hδle, hhigher⟩ :=
    compact_small_slope_graph_secondAtExponent_even n (by omega : 1 ≤ n)
  refine ⟨δ, hδ, hδle, ?_⟩
  intro Ω hΩ χ hχ hχc hslope η₀ η₁ hη₀ hc₀ hη₁ hc₁ hdom₀ hdom₁
    D hD hDS hDH hs hone f P hf₂ hfq hP
  have hH : IsOpen H := by
    exact isOpen_lt continuous_const (by fun_prop)
  have hη₀₂ : ContDiff ℝ 2 η₀ := hη₀.of_le (by norm_cast)
  have hη₁₂ : ContDiff ℝ 2 η₁ := hη₁.of_le (by norm_cast)
  let S := euclideanGraphLift χ ⁻¹' Ω
  let U := P ∘ euclideanGraphLift χ
  let F := f ∘ euclideanGraphLift χ
  let A := graphCoefficientField χ
  let v₀ := fun x => η₀ x * S.indicator U x
  let v₁ := fun x => η₁ x * S.indicator U x
  have hv₀off (x : E) (hx : x ∉ tsupport η₀) : v₀ x = 0 := by
    simp [v₀, image_eq_zero_of_notMem_tsupport hx]
  have hv₁off (x : E) (hx : x ∉ tsupport η₁) : v₁ x = 0 := by
    simp [v₁, image_eq_zero_of_notMem_tsupport hx]
  have hv₁c : HasCompactSupport v₁ := by
    apply hc₁.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro x hx
    exact by_contra (fun h => hx (hv₁off x h))

  have houter := rough_localized_graph_poisson hΩ hH hχ hχc
    hη₀ hc₀ hdom₀ hf₂ hP
  obtain ⟨w₀, hw₀₂⟩ := localized_graph_poisson_H2 hΩ hχ hχc
    hη₀₂ hc₀ houter
  change DeGiorgi.MemW1pWitness 2 v₀ H at w₀

  let q : ℝ := (2 * n : ℕ)
  have hq : 2 < q := by
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [q]
    push_cast
    linarith
  obtain ⟨hr₁, hr₂, hrq⟩ := supercritical_exponent_choice hq
  have hcast : ENNReal.ofReal q = ((2 * n : ℕ) : ℝ≥0∞) := by
    simp [q]
  let wq₀ := halfPlane_compactH2_higherExponentWitness
    hr₁ hr₂ hc₀ hv₀off w₀ hw₀₂
  have hwqexp : ENNReal.ofReal (2 * (2 * q / (2 + q)) /
        (2 - 2 * q / (2 + q))) = ((2 * n : ℕ) : ℝ≥0∞) := by
    rw [hrq, hcast]
  let wq : DeGiorgi.MemW1pWitness (2 * n : ℕ) v₀ H :=
    hwqexp ▸ wq₀
  have hwqgrad : wq.weakGrad = w₀.weakGrad := by
    dsimp only [wq]
    generalize hwqexp = e
    revert e
    generalize ((2 * n : ℕ) : ℝ≥0∞) = p
    intro e
    cases e
    rfl

  have he : EqOn v₀ U D := by
    intro x hx
    change η₀ x * S.indicator U x=U x
    rw [hone hx,indicator_of_mem (hDS hx),one_mul]
  have hinner := rough_localized_graph_poisson hΩ hH hχ hχc
    hη₁ hc₁ hdom₁ hf₂ hP
  rcases hinner with ⟨_, hv₁, wu, w₁, _, _, hG, heqn⟩
  change DeGiorgi.MemW1pWitness 2 U S at wu
  change DeGiorgi.MemW1pWitness 2 v₁ H at w₁
  obtain ⟨wB, hscalar⟩ :=
    nested_cutoff_scalar_identity (f := F) hH hD hDS hDH wu w₀ he hs
      hχ hη₁₂ hc₁
  let B := cutoffFlux S A U η₁
  let G := cutoffForcing S A wu.weakGrad F η₁
  let a : Fin 2 → E → ℝ :=
    fun j x => (A x (DeGiorgi.smoothGradField η₁ x)) j
  let g := cutoffScalarSource a (fun x => η₁ x * F x) v₀ w₀.weakGrad
  have hg₂ : MemLp g 2 (volume.restrict H) :=
    scalarSource_memLp hχ hη₁₂ hc₁ w₀
      (cutoff_pullback_memLp hΩ hχ hη₁.continuous hc₁ hdom₁ hf₂)
  have hgq : MemLp g (2 * n : ℕ) (volume.restrict H) := by
    have h := scalarSource_memLp hχ hη₁₂ hc₁ wq
      (cutoff_pullback_memLp hΩ hχ hη₁.continuous hc₁ hdom₁ hfq)
    rw [hwqgrad] at h
    exact h
  refine ⟨w₁, hhigher hχ hχc hslope hv₁ hv₁c w₁ hg₂ hgq ?_⟩
  obtain ⟨_,hscalarEq⟩ := sobolev_forcing_scalar_reduction hH w₁ wB (hG.restrict H)
    (fun φ hφ wφ => (heqn φ hφ wφ).2.2.2)
  intro φ hφ wφ
  exact (hscalarEq φ hφ wφ).trans (integral_congr_ae
    (hscalar.mono (fun _ hx => congrArg (fun t : ℝ => t*φ _) hx)))

end PlanarArxiv.BoundaryGeometry
