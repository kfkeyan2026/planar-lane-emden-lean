import PaperGreenTesting

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory Metric Filter PlanarPDE PlanarPDE.NormalizedBoundary
open scoped ENNReal Topology
namespace PlanarArxiv.GreenOperator
local notation "P" => EuclideanSpace ℝ (Fin 2)
variable (D : PlanarPDE.Domain) (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)

/-- The absolute integral in the observation variable is uniformly bounded
over all poles. Translation invariance supplies a single dominating mass. -/
theorem uniform_mass : ∃ M : ℝ, ∀y∈D.region,
    IntegrableOn (fun x=>K D hg (x,y)) D.region ∧ (∫ x in D.region,K D hg (x,y)) ≤ M := by
  let k := GreenQuotient.logKernel (radius D)
  have hi : Integrable k := by
    have h := GreenQuotient.logKernel_memLp (radius_pos D) (show 0<(1:ℝ) by norm_num)
    simpa only [ENNReal.ofReal_one,memLp_one_iff_integrable] using h
  have hn := GreenQuotient.logKernel_nonneg (radius_pos D)
  refine ⟨∫ x,k x,?_⟩
  intro y hy
  have ht := hi.comp_sub_right y
  have hle : ∀ᵐ x ∂volume.restrict D.region, ‖K D hg (x,y)‖≤ k (x-y) := by
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    obtain ⟨h0,hu⟩ := kernel_bounds D hg hx hy
    have hb := mem_ball_zero_iff.mpr (dist_lt_radius D (subset_closure hx) (subset_closure hy))
    simpa only [Real.norm_of_nonneg h0,k,GreenQuotient.logKernel,indicator_of_mem hb] using hu
  have hm := (measurable_K D hg).comp (measurable_id.prodMk (measurable_const (a:=y)))
  have hI := ht.integrableOn.mono' hm.aestronglyMeasurable hle
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ x in D.region,k (x-y) := integral_mono_ae hI ht.integrableOn
      (hle.mono fun x h=>(le_abs_self _).trans h)
    _ ≤ ∫ x,k (x-y) := setIntegral_le_integral ht (.of_forall fun x=>hn (x-y))
    _ = _ := integral_sub_right_eq_self k y

/-- Fubini for signed L¹ sources and arbitrary bounded measurable test
factors. Absolute convergence is derived from the uniform column bound. -/
theorem swap_integrals {f g : P→ℝ} (hf : Measurable f) (hfi : IntegrableOn f D.region)
    (hg' : Measurable g) {B : ℝ} (hB : 0≤B) (hb : ∀x∈D.region, |g x|≤B) :
    (∫ x in D.region, potential D hg f x*g x) =
      ∫ y in D.region, (∫ x in D.region,K D hg (x,y)*g x)*f y := by
  let μ := volume.restrict D.region
  let F := fun w : P×P=>K D hg w*g w.1*f w.2
  have hm : Measurable F := ((measurable_K D hg).mul (hg'.comp measurable_fst)).mul
    (hf.comp measurable_snd)
  obtain ⟨M,hM⟩ := uniform_mass D hg
  have hcol y (hy : y∈D.region) : Integrable (fun x=>F (x,y)) μ ∧
      (∫ x,‖F (x,y)‖ ∂μ) ≤ M*B*|f y| := by
    obtain ⟨hki,hkm⟩ := hM y hy
    have hmaj := (hki.mul_const B).mul_const |f y|
    have hle : ∀ᵐ x ∂μ, ‖F (x,y)‖ ≤ K D hg (x,y)*B*|f y| := by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      simp only [F,Real.norm_eq_abs,abs_mul,abs_of_nonneg (kernel_bounds D hg hx hy).1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hb x hx)
        (kernel_bounds D hg hx hy).1) (abs_nonneg _)
    have hI := hmaj.mono' (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable hle
    refine ⟨hI,(integral_mono_ae hI.norm hmaj hle).trans ?_⟩
    simp only [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hkm hB) (abs_nonneg _)
  have hprod : Integrable F (μ.prod μ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy using (hcol y hy).1
    · apply (hfi.abs.const_mul (M*B)).mono'
        hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
      rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
      exact (hcol y hy).2
  calc
    _ = ∫ x, ∫ y,F (x,y) ∂μ ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      change (∫ y,K D hg (x,y)*f y ∂μ)*g x = _
      rw [←integral_mul_const]
      apply integral_congr_ae
      exact Eventually.of_forall (fun y=>by dsimp only [F]; ring)
    _ = ∫ y, ∫ x,F (x,y) ∂μ ∂μ := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      exact integral_mul_const (f y) (fun x=>K D hg (x,y)*g x)

theorem distribution {f : P→ℝ} (hf : Measurable f) (hfi : IntegrableOn f D.region)
    {φ : P→ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ⊆D.region) :
    (∫ x in D.region, potential D hg f x*(-Laplacian.laplacian φ x)) =
      ∫ y in D.region,φ y*f y := by
  have hcont : Continuous (fun x=> -Laplacian.laplacian φ x) :=
    (continuous_iff_continuousAt.mpr (fun _=>hφ.contDiffAt.continuousAt_laplacian)).neg
  obtain ⟨B,hB⟩ := D.compact.exists_bound_of_continuousOn hcont.continuousOn
  rw [swap_integrals D hg hf hfi hcont.measurable (le_max_right B 0)
    (fun x hx=>(hB x (subset_closure hx)).trans (le_max_left _ _))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
  rw [(test_fixed_pole D hg hy hφ hc hs).2]

end PlanarArxiv.GreenOperator
