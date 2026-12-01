import ProjectionRigidCoordinates
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace DeGiorgi
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryGeometry.Rigid

theorem weakGrad_integral_mul_fderiv
    {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : HasWeakGrad G U Ω) (hU : LocallyIntegrableOn U Ω volume)
    (hG : LocallyIntegrableOn G Ω volume) (v : EuclideanSpace ℝ (Fin d))
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, U x * fderiv ℝ φ x v) = -∫ x in Ω, ⟪G x, v⟫_ℝ * φ x := by
  have hint {W ψ : EuclideanSpace ℝ (Fin d) → ℝ}
      (hW : LocallyIntegrableOn W Ω volume) (hψ : Continuous ψ)
      (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
      Integrable (fun x => W x * ψ x) (volume.restrict Ω) := by
    apply Integrable.mono_measure _ Measure.restrict_le_self
    apply (integrableOn_iff_integrable_of_support_subset
      ((subset_tsupport (fun x => W x * ψ x)).trans tsupport_mul_subset_right)).mp
    exact (hW.integrableOn_compact_subset hψs hψc).mul_continuousOn hψ.continuousOn hψc
  have hUi (i : Fin d) := hint hU
    ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφc.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))
    ((tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)).trans hφs)
  have hGi (i : Fin d) : Integrable (fun x => G x i * φ x) (volume.restrict Ω) :=
    hint ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).locallyIntegrableOn_comp hG) hφ.continuous hφc hφs
  have hv : (∑ i, v i • EuclideanSpace.single i 1) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  have hd (x) : fderiv ℝ φ x v = ∑ i, v i * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [← hv]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hg (x) : ⟪G x, v⟫_ℝ = ∑ i, v i * G x i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
  simp only [hd, hg, Finset.mul_sum, Finset.sum_mul]
  have hl (i x) : U x * (v i * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      v i * (U x * fderiv ℝ φ x (EuclideanSpace.single i 1)) := by ring
  simp_rw [hl, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hUi i).const_mul (v i)),
    integral_finsetSum _ (fun i _ => (hGi i).const_mul (v i))]
  simp only [integral_const_mul, h _ φ hφ hφc hφs, mul_neg, Finset.sum_neg_distrib]

local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- Genuine weak-gradient transport under any rigid coordinate chart.
The transformed gradient is the inverse orthogonal image of the original
actual weak gradient, as required by the true chain rule. -/
theorem weakGrad_comp_chart (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω : Set V} {u : V → ℝ} {G : V → V}
    (h : DeGiorgi.HasWeakGrad G u Ω)
    (hu : LocallyIntegrableOn u Ω volume) (hG : LocallyIntegrableOn G Ω volume) :
    DeGiorgi.HasWeakGrad (fun x => e.symm (G (chart e a x)))
      (u ∘ chart e a) ((chart e a) ⁻¹' Ω) := by
  intro i φ hφ hφc hφs
  let ψ : V → ℝ := φ ∘ (chart e a).symm
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (chart_symm_contDiff e a)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (chart e a).symm
  have hψs : tsupport ψ ⊆ Ω := by
    intro y hy
    have hm := hφs (tsupport_comp_subset_preimage φ (chart e a).symm.continuous hy)
    simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hm
  have hd (x : V) : fderiv ℝ ψ (chart e a x) (e (EuclideanSpace.single i 1)) =
      fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    have heq : ψ ∘ chart e a = φ := by ext y; simp [ψ]
    have hh := ((hψ.differentiable (by simp) (chart e a x)).hasFDerivAt.comp x
      (chart_hasFDerivAt e a x)).fderiv
    rw [heq] at hh
    exact (congrArg (fun L => L (EuclideanSpace.single i 1)) hh).symm
  have hg (x : V) : ⟪G (chart e a x), e (EuclideanSpace.single i 1)⟫_ℝ =
      e.symm (G (chart e a x)) i := by
    calc
      _ = ⟪e.symm (G (chart e a x)), EuclideanSpace.single i 1⟫_ℝ :=
        (e.symm.inner_map_eq_flip _ _).symm
      _ = _ := by simp [EuclideanSpace.inner_single_right]
  have hm := chart_restrict_measurePreserving e a Ω
  have hl := hm.integral_comp (chart e a).measurableEmbedding
    (fun y => u y*fderiv ℝ ψ y (e (EuclideanSpace.single i 1)))
  have hr := hm.integral_comp (chart e a).measurableEmbedding
    (fun y => ⟪G y,e (EuclideanSpace.single i 1)⟫_ℝ * ψ y)
  simp only [hd] at hl
  have htest (x : V) : ψ (chart e a x) = φ x := by simp [ψ]
  simp only [hg,htest] at hr
  exact hl.trans ((weakGrad_integral_mul_fderiv h hu hG (e (EuclideanSpace.single i 1))
    hψ hψc hψs).trans (congrArg Neg.neg hr.symm))

end RadialPower.ProjectionBoundaryGeometry.Rigid
