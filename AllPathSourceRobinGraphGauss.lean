import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval

namespace PlanarPDE.AllPathSourceRobin

def graphGaussLift (ψ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, z.2 + ψ z.1)

theorem graph_rectangle_gauss {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    {P Q : ℝ × ℝ → ℝ} {a b h : ℝ} (hab : a < b) (hh : 0 < h)
    (hPc : ContinuousOn P (graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h)))
    (hQc : ContinuousOn Q (graphGaussLift ψ '' (Icc a b ×ˢ Icc 0 h)))
    (hPd : ∀ z ∈ Ioo a b ×ˢ Ioo 0 h,
      DifferentiableAt ℝ P (graphGaussLift ψ z))
    (hQd : ∀ z ∈ Ioo a b ×ˢ Ioo 0 h,
      DifferentiableAt ℝ Q (graphGaussLift ψ z))
    (hi : IntegrableOn (fun z =>
      fderiv ℝ P (graphGaussLift ψ z) (1, 0) +
      fderiv ℝ Q (graphGaussLift ψ z) (0, 1))
      (Icc a b ×ˢ Icc 0 h)) :
    (∫ z in Icc a b ×ˢ Icc 0 h,
      fderiv ℝ P (graphGaussLift ψ z) (1, 0) +
      fderiv ℝ Q (graphGaussLift ψ z) (0, 1)) =
      ((∫ x in a..b, Q (x, h + ψ x) - deriv ψ x * P (x, h + ψ x)) -
       (∫ x in a..b, Q (x, ψ x) - deriv ψ x * P (x, ψ x))) +
       (∫ y in (0 : ℝ)..h, P (b, y + ψ b)) -
       (∫ y in (0 : ℝ)..h, P (a, y + ψ a)) := by
  let L : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let M : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let dg : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    fun z => L.prod (M + deriv ψ z.1 • L)
  let A : ℝ × ℝ → ℝ := fun z => P (graphGaussLift ψ z)
  let B : ℝ × ℝ → ℝ :=
    fun z => Q (graphGaussLift ψ z) - deriv ψ z.1 * P (graphGaussLift ψ z)
  let A' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun z => (fderiv ℝ P (graphGaussLift ψ z)).comp (dg z)
  let B' : (ℝ × ℝ) → (ℝ × ℝ) →L[ℝ] ℝ :=
    fun z =>
      (fderiv ℝ Q (graphGaussLift ψ z)).comp (dg z) -
        (deriv ψ z.1 • A' z +
          P (graphGaussLift ψ z) • (deriv (deriv ψ) z.1 • L))
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hψdd : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have hψdc : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
  have hdψ (z : ℝ × ℝ) :
      HasFDerivAt (fun w : ℝ × ℝ => ψ w.1) (deriv ψ z.1 • L) z := by
    convert! (hψd z.1).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt using 1
  have hdψ' (z : ℝ × ℝ) :
      HasFDerivAt (fun w : ℝ × ℝ => deriv ψ w.1)
        (deriv (deriv ψ) z.1 • L) z := by
    convert! (hψdd z.1).hasDerivAt.comp_hasFDerivAt z L.hasFDerivAt using 1
  have hdg (z : ℝ × ℝ) :
      HasFDerivAt (graphGaussLift ψ) (dg z) z := by
    exact L.hasFDerivAt.prodMk (M.hasFDerivAt.add (hdψ z))
  have hgc : Continuous (graphGaussLift ψ) :=
    continuous_fst.prodMk (continuous_snd.add (hψ.continuous.comp continuous_fst))
  have hAc : ContinuousOn A (Icc a b ×ˢ Icc 0 h) :=
    hPc.comp hgc.continuousOn (by
      intro z hz
      exact mem_image_of_mem _ hz)
  have hQgc : ContinuousOn (fun z => Q (graphGaussLift ψ z))
      (Icc a b ×ˢ Icc 0 h) :=
    hQc.comp hgc.continuousOn (by
      intro z hz
      exact mem_image_of_mem _ hz)
  have hBc : ContinuousOn B (Icc a b ×ˢ Icc 0 h) :=
    hQgc.sub ((hψdc.comp continuous_fst).continuousOn.mul hAc)
  have hAd : ∀ z ∈ Ioo a b ×ˢ Ioo 0 h, HasFDerivAt A (A' z) z := by
    intro z hz
    exact (hPd z hz).hasFDerivAt.comp z (hdg z)
  have hBd : ∀ z ∈ Ioo a b ×ˢ Ioo 0 h, HasFDerivAt B (B' z) z := by
    intro z hz
    exact ((hQd z hz).hasFDerivAt.comp z (hdg z)).sub
      ((hdψ' z).mul (hAd z hz))
  have hdiv (z : ℝ × ℝ) :
      A' z (1, 0) + B' z (0, 1) =
        fderiv ℝ P (graphGaussLift ψ z) (1, 0) +
        fderiv ℝ Q (graphGaussLift ψ z) (0, 1) := by
    have hv : ((1 : ℝ), deriv ψ z.1) =
        ((1, 0) : ℝ × ℝ) + deriv ψ z.1 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    change
      fderiv ℝ P (graphGaussLift ψ z)
          (1, (0 : ℝ) + deriv ψ z.1 • (1 : ℝ)) +
        (fderiv ℝ Q (graphGaussLift ψ z)
            (0, (1 : ℝ) + deriv ψ z.1 • (0 : ℝ)) -
          (deriv ψ z.1 •
              fderiv ℝ P (graphGaussLift ψ z)
                (0, (1 : ℝ) + deriv ψ z.1 • (0 : ℝ)) +
            P (graphGaussLift ψ z) •
              (deriv (deriv ψ) z.1 • (0 : ℝ)))) =
        fderiv ℝ P (graphGaussLift ψ z) (1, 0) +
          fderiv ℝ Q (graphGaussLift ψ z) (0, 1)
    simp only [smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
    rw [hv, map_add, map_smul]
    simp only [smul_eq_mul]
    ring
  have hrect : Icc (a, (0 : ℝ)) (b, h) = Icc a b ×ˢ Icc 0 h := by
    ext z
    constructor
    · rintro ⟨hz₁, hz₂⟩
      exact ⟨⟨hz₁.1, hz₂.1⟩, ⟨hz₁.2, hz₂.2⟩⟩
    · rintro ⟨hz₁, hz₂⟩
      exact ⟨⟨hz₁.1, hz₂.1⟩, ⟨hz₁.2, hz₂.2⟩⟩
  have hAi : IntegrableOn (fun z => A' z (1, 0) + B' z (0, 1))
      (Icc (a, (0 : ℝ)) (b, h)) := by
    simpa only [hrect, hdiv] using hi
  have hGauss :=
    integral_divergence_prod_Icc_of_hasFDerivAt_of_le
      A B A' B' (a, (0 : ℝ)) (b, h)
      (show (a, (0 : ℝ)) ≤ (b, h) from ⟨hab.le, hh.le⟩)
      (by simpa only [hrect] using hAc)
      (by simpa only [hrect] using hBc)
      hAd hBd hAi
  simp only [hrect, hdiv] at hGauss
  dsimp only [A, B, graphGaussLift] at hGauss
  simpa only [graphGaussLift, zero_add] using! hGauss

end PlanarPDE.AllPathSourceRobin
