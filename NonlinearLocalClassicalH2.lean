import NonlinearCompactClassicalH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators ContDiff
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Local equality to a genuine global H2 representative transports the
actual Hessian, not an unrelated assigned second jet. -/
theorem local_classical_w22_of_equal_global
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {f g : E → ℝ} (hf : ContDiffOn ℝ 2 f Ω) (hg : ContDiff ℝ 2 g)
    (heq : EqOn f g Ω) {a D : ℝ} (ha : 0 ≤ a)
    (hfg : ∀x∈Ω,|f x| ≤ a ∧ ‖fderiv ℝ f x‖ ≤ a)
    (hglobal : HasActualW22Bound g univ D) :
    HasActualW22Bound f Ω
      (5*a*(volume Ω).toReal^(1/2 : ℝ)+16*D) := by
  obtain ⟨w,wd,hsize⟩ := hglobal
  obtain ⟨hH,hHN⟩ := classical_hessian_memLp_of_w22 isOpen_univ hg.contDiffOn w wd
  simp only [Measure.restrict_univ] at hH hHN
  have hHnorm : lpNorm (fun x => iteratedFDeriv ℝ 2 g x) 2 volume ≤ 4*D :=
    hHN.trans (mul_le_mul_of_nonneg_left hsize (by norm_num))
  have he (x : E) (hx : x∈Ω) : iteratedFDeriv ℝ 2 f x=iteratedFDeriv ℝ 2 g x := by
    have hl : f =ᶠ[𝓝 x] g := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      exact heq hy
    exact (hl.iteratedFDeriv (𝕜:=ℝ) 2).self_of_nhds
  have hae : (fun x => iteratedFDeriv ℝ 2 f x) =ᵐ[volume.restrict Ω]
      (fun x => iteratedFDeriv ℝ 2 g x) :=
    (ae_restrict_mem hΩ.measurableSet).mono (fun x hx => he x hx)
  have hfH : MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω) :=
    (memLp_congr_ae hae).mpr (hH.restrict Ω)
  have hfHN : lpNorm (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω) ≤ 4*D := by
    rw [←toReal_eLpNorm hfH.aestronglyMeasurable,eLpNorm_congr_ae hae]
    apply (ENNReal.toReal_mono hH.eLpNorm_ne_top
      (eLpNorm_restrict_le _ _ _ _)).trans
    simpa only [toReal_eLpNorm hH.aestronglyMeasurable] using hHnorm
  obtain ⟨h0,h0n⟩ := bounded_continuous_memLp_lpNorm hΩ hb hf.continuousOn ha
    (fun x hx => (hfg x hx).1)
  have hDc : ContinuousOn (fderiv ℝ f) Ω :=
    (hf.fderiv_of_isOpen hΩ (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).continuousOn
  obtain ⟨h1,h1n⟩ := bounded_continuous_memLp_lpNorm hΩ hb hDc ha
    (fun x hx => (hfg x hx).2)
  refine ⟨classicalL2Witness hΩ (hf.of_le (by norm_num)) h0 h1,
    classicalSecondL2Witness hΩ hf h1 hfH,?_⟩
  have hh := classicalSecondL2Witness_size_le hΩ hf h0 h1 hfH
  nlinarith only [hh,h0n,h1n,hfHN]

end RadialPower.Residual.Spatial
