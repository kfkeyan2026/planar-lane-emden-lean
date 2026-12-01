import PaperInteriorGreenKernels
import SignedGreenConvexIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open ContinuousLinearMap
open PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear RadialPower.SignedGreen
open scoped Topology
namespace PlanarArxiv.Concentration

theorem cutoff_green_hasFDerivAt (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    (χ : PlanarPDE.Plane → ℝ) (hs : tsupport χ ⊆ D.region)
    {x : PlanarPDE.Plane} (hx : x ∈ D.region) (hxs : x ∉ tsupport χ)
    (y : closure D.region) :
    HasFDerivAt (fun z => χ y*Perron.green D hg z y)
      (χ y • greenSpatialDerivative D hg x y) x := by
  by_cases hz : χ y=0
  · simpa only [hz,zero_mul,zero_smul] using (hasFDerivAt_const (0:ℝ) x)
  · have hy : (y : PlanarPDE.Plane) ∈ tsupport χ := subset_closure hz
    have hne : x ≠ (y : PlanarPDE.Plane) := fun he => hxs (he.symm ▸ hy)
    have hG := (Perron.green_C1 D hg hx (hs hy) hne).differentiableAt (by norm_num)
    have he : (ContinuousLinearMap.id ℝ PlanarPDE.Plane).prod
        (0 : PlanarPDE.Plane →L[ℝ] PlanarPDE.Plane)=
        ContinuousLinearMap.inl ℝ PlanarPDE.Plane PlanarPDE.Plane := by ext z <;> rfl
    have hj : HasFDerivAt (fun z : PlanarPDE.Plane => (z,(y : PlanarPDE.Plane)))
        (ContinuousLinearMap.inl ℝ PlanarPDE.Plane PlanarPDE.Plane) x := by
      rw [←he]
      exact (hasFDerivAt_id x).prodMk (hasFDerivAt_const (y : PlanarPDE.Plane) x)
    exact (hG.hasFDerivAt.comp x hj).const_smul (χ y)

/-- Differentiation of the localized Green integral is proved from the
actual C²-domain kernel. The source measure may have several atoms. -/
theorem cutoff_green_integral_hasFDerivWithinAt (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set PlanarPDE.Plane} (hSc : IsCompact S) (hSv : Convex ℝ S) (hS : S ⊆ D.region)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ)) (μ : FiniteMeasure (closure D.region))
    {x : PlanarPDE.Plane} (hx : x ∈ S) :
    HasFDerivWithinAt
      (fun z => ∫ y : closure D.region, χ y*Perron.green D hg z y ∂(μ : Measure (closure D.region)))
      (∫ y : closure D.region, χ y • greenSpatialDerivative D hg x y ∂(μ : Measure (closure D.region))) S x := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  have hd (z : PlanarPDE.Plane) (hz : z ∈ S) (y : closure D.region) :
      HasFDerivWithinAt (fun t => χ y*Perron.green D hg t y)
        (χ y • greenSpatialDerivative D hg z y) S z :=
    (cutoff_green_hasFDerivAt D hg χ hs (hS hz) (fun hy => Set.disjoint_left.mp hsep hz hy) y).hasFDerivWithinAt
  have h := compact_convex_kernel_hasFDerivWithinAt hSc hSv (μ : Measure (closure D.region))
    (integrable_const (1:ℝ))
    (fun z y => χ y*Perron.green D hg z y)
    (fun z y => χ y • greenSpatialDerivative D hg z y)
    (interior_cutoff_green_continuous D hg hS χ hχ hs hsep)
    (interior_cutoff_gradient_continuous D hg hS χ hχ hs hsep) hd hx
  simpa only [mul_one,one_smul] using h

theorem cutoff_green_integral_fderiv (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set PlanarPDE.Plane} (hSc : IsCompact S) (hSv : Convex ℝ S) (hS : S ⊆ D.region)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ)) (μ : FiniteMeasure (closure D.region))
    {x : PlanarPDE.Plane} (hx : x ∈ interior S) :
    fderiv ℝ
      (fun z => ∫ y : closure D.region, χ y*Perron.green D hg z y ∂(μ : Measure (closure D.region))) x =
      ∫ y : closure D.region, χ y • greenSpatialDerivative D hg x y ∂(μ : Measure (closure D.region)) :=
  ((cutoff_green_integral_hasFDerivWithinAt D hg hSc hSv hS χ hχ hs hsep μ
    (interior_subset hx)).hasFDerivAt (mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset)).fderiv

/-- Genuine C¹ convergence of the localized potentials follows from weak
convergence of arbitrary finite source measures, uniformly on the interior
of a compact convex separated target set. -/
theorem cutoff_green_integrals_C1_uniform (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {S : Set PlanarPDE.Plane} (hSc : IsCompact S) (hSv : Convex ℝ S) (hS : S ⊆ D.region)
    (χ : PlanarPDE.Plane → ℝ) (hχ : Continuous χ) (hs : tsupport χ ⊆ D.region)
    (hsep : Disjoint S (tsupport χ))
    {μn : ℕ → FiniteMeasure (closure D.region)} {μ : FiniteMeasure (closure D.region)}
    (hw : Tendsto μn atTop (𝓝 μ)) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ interior S,
      |(∫ y : closure D.region, χ y*Perron.green D hg x y ∂(μn n : Measure (closure D.region)))-
        (∫ y : closure D.region, χ y*Perron.green D hg x y ∂(μ : Measure (closure D.region)))|+
      ‖fderiv ℝ (fun z => ∫ y : closure D.region, χ y*Perron.green D hg z y
          ∂(μn n : Measure (closure D.region))) x-
        fderiv ℝ (fun z => ∫ y : closure D.region, χ y*Perron.green D hg z y
          ∂(μ : Measure (closure D.region))) x‖ < ε := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  have hi (σ : FiniteMeasure (closure D.region)) (x : PlanarPDE.Plane) (hx : x ∈ S) :
      Integrable (fun y : closure D.region => χ y • greenSpatialDerivative D hg x y)
        (σ : Measure (closure D.region)) := by
    have hc := (interior_cutoff_gradient_continuous D hg hS χ hχ hs hsep).comp
      ((continuous_const : Continuous (fun _ : closure D.region => (⟨x,hx⟩ : S))).prodMk continuous_id)
    change Continuous (fun y : closure D.region => χ y • greenSpatialDerivative D hg x y) at hc
    let Ψ : C(closure D.region,PlanarPDE.Plane →L[ℝ] ℝ) := ⟨_,hc⟩
    have hh := (integrable_const (1:ℝ) : Integrable (fun _ : closure D.region => (1:ℝ))
      (σ : Measure (closure D.region))).smul_bdd ‖Ψ‖ hc.aestronglyMeasurable
        (Eventually.of_forall fun y => ContinuousMap.norm_coe_le_norm Ψ y)
    change Integrable (fun y : closure D.region => (1:ℝ) •
      (χ y • greenSpatialDerivative D hg x y)) (σ : Measure (closure D.region)) at hh
    simpa only [one_smul] using hh
  intro ε hε
  have hv := interior_cutoff_green_weak_uniform D hg hSc hS χ hχ hs hsep hw (ε/3) (by positivity)
  have hd := interior_cutoff_gradient_weak_uniform D hg hSc hS χ hχ hs hsep hw (ε/3) (by positivity)
  filter_upwards [hv,hd] with n hnV hnD x hx
  have hxS := interior_subset hx
  rw [cutoff_green_integral_fderiv D hg hSc hSv hS χ hχ hs hsep (μn n) hx,
    cutoff_green_integral_fderiv D hg hSc hSv hS χ hχ hs hsep μ hx]
  have hnorm : ‖(∫ y : closure D.region, χ y • greenSpatialDerivative D hg x y
      ∂(μn n : Measure (closure D.region)))-
      (∫ y : closure D.region, χ y • greenSpatialDerivative D hg x y
      ∂(μ : Measure (closure D.region)))‖ ≤ ε/3 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    rw [sub_apply,ContinuousLinearMap.integral_apply (hi (μn n) x hxS),
      ContinuousLinearMap.integral_apply (hi μ x hxS)]
    simpa only [smul_apply,smul_eq_mul,Real.norm_eq_abs] using
      (hnD x hxS v hv.le).le
  have hvx := hnV x hxS
  linarith

end PlanarArxiv.Concentration
