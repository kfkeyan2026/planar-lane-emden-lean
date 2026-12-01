import ProjectionPartialApproximation

-- Local support integration identity adapted from the pinned user library;
-- source provenance and extraction are retained in the companion script.
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Metric Filter Topology Set Function DeGiorgi
open scoped ENNReal NNReal Convolution Pointwise BigOperators
namespace RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
open RadialPower.ProjectionBoundaryRegularity PartialApproxSupport
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem convolution_fderiv_eq_convolution_weakPartial_of_support
    {u g : E → ℝ} {i : Fin d} {Ω : Set E}
    (hweak : DeGiorgi.HasWeakPartialDeriv i g u Ω)
    {φ : E → ℝ} (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_compact : HasCompactSupport φ) (x : E)
    (hsupport : ∀ y, x - y ∈ tsupport φ → y ∈ Ω) :
    ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x =
      (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
  classical
  let T : Homeomorph E E := (Homeomorph.neg E).trans (Homeomorph.addLeft x)
  let ψ : E → ℝ := φ ∘ T
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    let h : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      hφ_smooth.comp (contDiff_const.add contDiff_id.neg)
    exact h
  have hψ_compact : HasCompactSupport ψ := by
    simpa [ψ, T, Function.comp] using hφ_compact.comp_homeomorph T
  have hψsupport : tsupport ψ ⊆ Ω := by
    intro y hy
    apply hsupport y
    have hm := tsupport_comp_subset_preimage φ T.continuous hy
    simpa [T, sub_eq_add_neg] using hm
  have key := hweak ψ hψ_smooth hψ_compact hψsupport
  have hderiv :
      ∀ t,
        (fderiv ℝ ψ t) (EuclideanSpace.single i 1) =
          - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) := by
    intro t
    have hraw :=
      (hφ_smooth.differentiable
        (show (((⊤ : ℕ∞) : WithTop ℕ∞)) ≠ 0 by simp) (x + -t)).hasFDerivAt.comp t
          ((hasFDerivAt_const x t).add (hasFDerivAt_id t).neg)
    have heq : ψ = φ ∘ ((fun _ : E => x) + -id) := by
      funext y
      simp [ψ, T]
    rw [← heq] at hraw
    rw [hraw.fderiv]
    simp
  have hkey :
      ∫ t, g t * ψ t ∂volume =
        ∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
    have hkey' :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, g t * ψ t ∂volume := by
      have hleft : (∫ t in Ω, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1)) =
          ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        have hn : t ∉ tsupport ψ := fun h => ht (hψsupport h)
        rw [fderiv_of_notMem_tsupport ℝ hn]
        simp
      have hright : (∫ t in Ω, g t * ψ t) = ∫ t, g t * ψ t := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hψsupport h))]
        simp
      simpa only [hleft, hright] using key
    have hderiv_int :
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
          -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
      calc
        ∫ t, u t * (fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume
          = ∫ t, -(u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1)) ∂volume := by
              refine integral_congr_ae ?_
              filter_upwards with t
              rw [hderiv t]
              ring
        _ = -∫ t, u t * (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume := by
              rw [integral_neg]
    linarith
  calc
      ((fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1))
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u) x
      = ∫ t, u t * (fderiv ℝ φ (x - t)) (EuclideanSpace.single i 1) ∂volume := by
          simpa [smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap
              (f := fun y => (fderiv ℝ φ y) (EuclideanSpace.single i 1)) (g := u) (x := x)
              (μ := volume))
    _ = ∫ t, g t * ψ t ∂volume := hkey.symm
    _ = (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x := by
          simpa [ψ, T, Function.comp, sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            smul_eq_mul, mul_comm] using
            (MeasureTheory.convolution_lsmul_swap (f := φ) (g := g) (x := x) (μ := volume)).symm

theorem partialMollification_fderiv_local {f g : E → ℝ} {i : Fin d}
    (hf : LocallyIntegrable f volume) {Ω : Set E}
    (hd : HasWeakPartialDeriv i g f Ω) (n : ℕ) (x : E)
    (hball : closedBall x (shrinkingBump (d := d) n).rOut ⊆ Ω) :
    fderiv ℝ (partialMollification f n) x (EuclideanSpace.single i 1) =
      partialMollification g n x := by
  let bump : E → ℝ := (shrinkingBump (d := d) n).normed volume
  let Dbump : E → E →L[ℝ] ℝ := fderiv ℝ bump
  let ei : E := EuclideanSpace.single i 1
  have hbump1 : ContDiff ℝ 1 bump := (shrinkingBump (d := d) n).contDiff_normed
  have hfd := (shrinkingBump (d := d) n).hasCompactSupport_normed.hasFDerivAt_convolution_left
    (L := ContinuousLinearMap.lsmul ℝ ℝ) hbump1 hf x
  have hDbump_cont : Continuous Dbump := hbump1.continuous_fderiv one_ne_zero
  have hDbump_compact : HasCompactSupport Dbump :=
    (shrinkingBump (d := d) n).hasCompactSupport_normed.fderiv (𝕜 := ℝ)
  have hfd' : fderiv ℝ (partialMollification f n) x ei =
      ((Dbump ⋆[ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ),volume] f) x) ei := by
    simpa [partialMollification,bump,Dbump,ei] using
      congrArg (fun A : E →L[ℝ] ℝ => A ei) hfd.fderiv
  have hconv_apply :
      ((Dbump ⋆[ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ),volume] f) x) ei =
        ((fun y => fderiv ℝ bump y ei) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x := by
    calc
      _ = ((f ⋆[ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip,volume] Dbump) x) ei := by
        simpa [ContinuousLinearMap.precompL,Dbump] using
          congrArg (fun F => F x ei) (MeasureTheory.convolution_flip
            (L := ContinuousLinearMap.precompR E (ContinuousLinearMap.lsmul ℝ ℝ).flip)
            (μ := volume) (f := f) (g := Dbump))
      _ = (f ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip,volume] (fun y => Dbump y ei)) x := by
        simpa [Dbump,bump] using MeasureTheory.convolution_precompR_apply
          (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip) (μ := volume) (f := f) (g := Dbump)
          (hf := hf) (hcg := hDbump_compact) (hg := hDbump_cont)
          (x₀ := x) (x := ei)
      _ = ((fun y => Dbump y ei) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x := by
        simpa [smul_eq_mul,mul_comm] using congrArg (fun F => F x)
          ((MeasureTheory.convolution_flip (L := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
            (μ := volume) (f := f) (g := fun y => Dbump y ei)).symm)
  rw [hfd',hconv_apply]
  apply convolution_fderiv_eq_convolution_weakPartial_of_support hd
    (shrinkingBump (d := d) n).contDiff_normed
    (shrinkingBump (d := d) n).hasCompactSupport_normed x

  intro y hy
  apply hball
  have hh : x-y ∈ closedBall (0 : E) (shrinkingBump (d := d) n).rOut := by
    simpa only [ContDiffBump.tsupport_normed_eq] using hy
  simpa only [mem_closedBall,dist_zero_right,dist_eq_norm,sub_zero,norm_sub_rev] using hh

end RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
