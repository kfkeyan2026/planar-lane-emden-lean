import NonlinearSpatialClassicalSobolev
import ProjectionCoordinateOperatorBounds
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators

namespace RadialPower.Residual.Spatial

open RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem weak_partial_eq_classical
    {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin 2} {g₁ g₂ f : E → ℝ}
    (h1 : DeGiorgi.HasWeakPartialDeriv i g₁ f Ω)
    (h2 : DeGiorgi.HasWeakPartialDeriv i g₂ f Ω)
    (hg₁ : LocallyIntegrable g₁ (volume.restrict Ω))
    (hclassicContinuous : ContinuousOn g₂ Ω) :
    g₁ =ᵐ[volume.restrict Ω] g₂ := by
  suffices h : ∀ᵐ x ∂(volume.restrict Ω), (g₁ - g₂) x = 0 by
    filter_upwards [h] with x hx
    simp only [Pi.sub_apply, sub_eq_zero] at hx
    exact hx
  rw [ae_restrict_iff' hΩ.measurableSet]
  apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ
  · exact
      (locallyIntegrableOn_of_locallyIntegrable_restrict hg₁).sub
        (hclassicContinuous.locallyIntegrableOn
          (μ := volume) hΩ.measurableSet)
  · intro φ hφ hcompact hsupport
    have eq1 := h1 φ hφ hcompact hsupport
    have eq2 := h2 φ hφ hcompact hsupport
    have h_eq : ∫ x in Ω, g₁ x * φ x = ∫ x in Ω, g₂ x * φ x := by
      linarith
    have h_zero : ∀ x, x ∉ Ω → φ x • (g₁ - g₂) x = 0 := by
      intro x hx
      have hφx : φ x = 0 := by
        by_contra h
        exact hx (hsupport (subset_tsupport _ h))
      simp [hφx]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h_zero]
    simp_rw [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub]
    · simp_rw [mul_comm (φ _)]
      linarith
    · have hprod :
          Integrable (fun x => φ x • g₁ x) (volume.restrict Ω) :=
        hg₁.integrable_smul_left_of_hasCompactSupport
          hφ.continuous hcompact
      simpa [smul_eq_mul] using hprod
    · have hprod : Integrable (fun x => g₂ x * φ x) volume :=
        SignedGreen.integrable_mul_compact_test
          hclassicContinuous hφ.continuous hcompact hsupport
      have hi : IntegrableOn (fun x => g₂ x * φ x) Ω volume :=
        hprod.integrableOn
      change Integrable (fun x => g₂ x * φ x) (volume.restrict Ω) at hi
      exact hi.congr (Filter.Eventually.of_forall (fun x => mul_comm (g₂ x) (φ x)))

/-- Identification of the first weak derivatives with the classical partials. -/
theorem weakGrad_ae_eq_classicalPartial
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω)
    (w : DeGiorgi.MemW1pWitness 2 f Ω) (i : Fin 2) :
    (fun x => w.weakGrad x i) =ᵐ[volume.restrict Ω]
      classicalPartial f i := by
  have hc : ContinuousOn (classicalPartial f i) Ω := by
    intro x hx
    have hd :=
      ((hf x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv
        (by norm_num)
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  exact weak_partial_eq_classical hΩ
    (w.isWeakGrad i)
    (SignedGreen.weakPartial_of_contDiffOn hΩ hf i)
    ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    hc

/-- Identification of the second weak derivatives uses the transported test
identity and uniqueness, rather than assuming any Hessian identification. -/
theorem secondWeakGrad_ae_eq_classicalPartial
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω)
    (w : DeGiorgi.MemW1pWitness 2 f Ω)
    (wd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (i j : Fin 2) :
    (fun x => (wd i).weakGrad x j) =ᵐ[volume.restrict Ω]
      classicalPartial (classicalPartial f i) j := by
  have hi := weakGrad_ae_eq_classicalPartial hΩ
    (hf.of_le (by norm_num)) w i
  have hweak :
      DeGiorgi.HasWeakPartialDeriv j
        (fun x => (wd i).weakGrad x j) (classicalPartial f i) Ω := by
    intro φ hφ hc hs
    refine (integral_congr_ae ?_).trans ((wd i).isWeakGrad j φ hφ hc hs)
    filter_upwards [hi] with x hx
    rw [hx]
  have hfi := classicalPartial_contDiffOn hΩ hf i
  have hc : ContinuousOn (classicalPartial (classicalPartial f i) j) Ω := by
    intro x hx
    have hd :=
      ((hfi x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_fderiv
        (by norm_num)
    exact (hd.clm_apply continuousAt_const).continuousWithinAt
  exact weak_partial_eq_classical hΩ
    hweak
    (SignedGreen.weakPartial_of_contDiffOn hΩ hfi j)
    (((wd i).weakGrad_component_memLp j).locallyIntegrable (by norm_num))
    hc

/-- The actual Hessian coordinate entries agree almost everywhere with the
second weak derivatives. The order of the coordinates follows the supplied
classical-partial differentiation formula. -/
theorem classical_hessian_coordinate_ae_eq
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω)
    (w : DeGiorgi.MemW1pWitness 2 f Ω)
    (wd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω)
    (i j : Fin 2) :
    (fun x =>
      iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.single j 1, EuclideanSpace.single i 1])
      =ᵐ[volume.restrict Ω] (fun x => (wd i).weakGrad x j) := by
  filter_upwards
    [secondWeakGrad_ae_eq_classicalPartial hΩ hf w wd i j,
      ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  have hfx : ContDiffAt ℝ 2 f x :=
    (hf x hxΩ).contDiffAt (hΩ.mem_nhds hxΩ)
  calc
    iteratedFDeriv ℝ 2 f x
        ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] =
        classicalPartial (classicalPartial f i) j x := by
      exact (classicalPartial_fderiv_eq hfx i
        (EuclideanSpace.single j 1)).symm
    _ = (wd i).weakGrad x j := hx.symm

/-- Reverse classical Sobolev identification on an arbitrary open set.

The factor four comes from the two-dimensional multilinear coordinate norm
bound. The scalar majorant is the sum of the norms of the four genuine weak
second derivatives, whose L2 norm is bounded by `w22Size`. -/
theorem classical_hessian_memLp_of_w22
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 2 f Ω)
    (w : DeGiorgi.MemW1pWitness 2 f Ω)
    (wd : ∀ i : Fin 2,
      DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) Ω) :
    MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω) ∧
      lpNorm (fun x => iteratedFDeriv ℝ 2 f x) 2 (volume.restrict Ω) ≤
        4 * w22Size w wd := by
  let μ := volume.restrict Ω
  let a : Fin 2 → Fin 2 → E → ℝ :=
    fun i j x => ‖(wd i).weakGrad x j‖
  let s : E → ℝ := (a 0 0 + a 0 1) + (a 1 0 + a 1 1)

  have ha (i j : Fin 2) : MemLp (a i j) 2 μ :=
    ((wd i).weakGrad_component_memLp j).norm
  have hs : MemLp s 2 μ :=
    ((ha 0 0).add (ha 0 1)).add ((ha 1 0).add (ha 1 1))
  have hs_nonneg (x : E) : 0 ≤ s x := by
    dsimp [s, a]
    positivity

  have hcoord :
      ∀ᵐ x ∂μ, ∀ i j : Fin 2,
        iteratedFDeriv ℝ 2 f x
            ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] =
          (wd i).weakGrad x j := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    exact classical_hessian_coordinate_ae_eq hΩ hf w wd i j

  have hbound :
      ∀ᵐ x ∂μ, ‖iteratedFDeriv ℝ 2 f x‖ ≤ 4 * s x := by
    filter_upwards [hcoord] with x hx
    apply plane_multilinear_two_norm_le_coordinate_bound
      (iteratedFDeriv ℝ 2 f x) (hs_nonneg x)
    intro i j
    rw [hx j i]
    fin_cases i <;> fin_cases j <;> dsimp [s, a]
    all_goals
      linarith only [
        abs_nonneg ((wd 0).weakGrad x 0),
        abs_nonneg ((wd 0).weakGrad x 1),
        abs_nonneg ((wd 1).weakGrad x 0),
        abs_nonneg ((wd 1).weakGrad x 1)]

  have hc : ContinuousOn (fun x => iteratedFDeriv ℝ 2 f x) Ω := by
    intro x hx
    exact
      (((hf x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_iteratedFDeriv
        (by norm_num)).continuousWithinAt
  have hm : AEStronglyMeasurable (fun x => iteratedFDeriv ℝ 2 f x) μ :=
    hc.aestronglyMeasurable hΩ.measurableSet
  have hfour : MemLp (fun x => 4 * s x) 2 μ :=
    hs.const_mul (4 : ℝ)
  have hmem : MemLp (fun x => iteratedFDeriv ℝ 2 f x) 2 μ :=
    hfour.mono' hm hbound

  have hs_norm :
      lpNorm s 2 μ ≤
        (lpNorm (a 0 0) 2 μ + lpNorm (a 0 1) 2 μ) +
          (lpNorm (a 1 0) 2 μ + lpNorm (a 1 1) 2 μ) := by
    calc
      lpNorm s 2 μ ≤
          lpNorm (a 0 0 + a 0 1) 2 μ +
            lpNorm (a 1 0 + a 1 1) 2 μ :=
        lpNorm_add_le ((ha 0 0).add (ha 0 1)) (by norm_num)
      _ ≤
          (lpNorm (a 0 0) 2 μ + lpNorm (a 0 1) 2 μ) +
            (lpNorm (a 1 0) 2 μ + lpNorm (a 1 1) 2 μ) :=
        add_le_add
          (lpNorm_add_le (ha 0 0) (by norm_num))
          (lpNorm_add_le (ha 1 0) (by norm_num))

  have ha_norm (i j : Fin 2) :
      lpNorm (a i j) 2 μ =
        l2Size Ω (fun x => (wd i).weakGrad x j) := by
    change
      lpNorm (fun x => ‖(wd i).weakGrad x j‖) 2 (volume.restrict Ω) =
        (eLpNorm (fun x => (wd i).weakGrad x j) 2
          (volume.restrict Ω)).toReal
    rw [lpNorm_norm ((wd i).weakGrad_component_memLp j).aestronglyMeasurable]
    exact
      (toReal_eLpNorm
        ((wd i).weakGrad_component_memLp j).aestronglyMeasurable).symm

  have hs_size : lpNorm s 2 μ ≤ w22Size w wd := by
    have hfzero : 0 ≤ l2Size Ω f := ENNReal.toReal_nonneg
    have hzero : 0 ≤ l2Size Ω (fun x => w.weakGrad x 0) :=
      ENNReal.toReal_nonneg
    have hone : 0 ≤ l2Size Ω (fun x => w.weakGrad x 1) :=
      ENNReal.toReal_nonneg
    rw [ha_norm 0 0, ha_norm 0 1, ha_norm 1 0, ha_norm 1 1] at hs_norm
    simp only [w22Size, w12Size, Fin.sum_univ_two]
    linarith only [hs_norm, hfzero, hzero, hone]

  have hnorm :
      lpNorm (fun x => iteratedFDeriv ℝ 2 f x) 2 μ ≤
        lpNorm (fun x => 4 * s x) 2 μ := by
    rw [← toReal_eLpNorm hm, ← toReal_eLpNorm hfour.aestronglyMeasurable]
    apply ENNReal.toReal_mono hfour.eLpNorm_ne_top
    exact eLpNorm_mono_ae_real hbound

  refine ⟨hmem, ?_⟩
  calc
    lpNorm (fun x => iteratedFDeriv ℝ 2 f x) 2 μ ≤
        lpNorm (fun x => 4 * s x) 2 μ := hnorm
    _ = 4 * lpNorm s 2 μ := by
      simpa using lpNorm_fun_natCast_mul 4 s 2 μ
    _ ≤ 4 * w22Size w wd :=
      mul_le_mul_of_nonneg_left hs_size (by norm_num)

end RadialPower.Residual.Spatial
