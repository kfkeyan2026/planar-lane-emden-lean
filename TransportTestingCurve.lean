import TransportTestingDerivative
import LinearTestingWeightSmooth

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace RadialPower.Matching

open ReducedEquations ProjectedLinear

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem testing_weight_curve_hasDerivAt {n : ℕ}
    (L : (Fin n → Plane) → ℝ) (ξ v : Fin n → Plane)
    (hL : DifferentiableAt ℝ L ξ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠ r in 𝓝 (0 : ℝ), χ r = 1)
    (i : Fin n) (j : Fin 2) (x W : Plane) (X : ℝ → Plane)
    (hX : HasDerivAt X W 0) (hX0 : X 0 = x) :
    HasDerivAt (fun t : ℝ => translationTestingWeight χ
      (Real.exp (-L (ξ + t • v))) ((ξ + t • v) i) j (X t))
      (deriv (fun t : ℝ => translationTestingWeight χ
        (Real.exp (-L (ξ + t • v))) ((ξ + t • v) i) j
        (x + t • W)) 0) 0 := by
  let G : ℝ × Plane → ℝ := fun p =>
    χ ‖p.2‖ * Real.exp p.1 ^ 2 *
      normalizedTranslationKernel j (Real.exp p.1 • p.2)
  have hcut : ContDiff ℝ 1 (fun r : Plane => χ ‖r‖) := by
    convert! radial_cutoff_contDiff (n := 1) hχ hnear (0 : Plane) using 1
    funext r
    simp only [sub_zero]
  have hker : ContDiff ℝ 1 (normalizedTranslationKernel j) :=
    (normalizedTranslationKernel_contDiff j).of_le (by simp)
  have hexp : ContDiff ℝ 1 (fun p : ℝ × Plane => Real.exp p.1) :=
    Real.contDiff_exp.comp contDiff_fst
  have hG : ContDiff ℝ 1 G := by
    exact ((hcut.comp contDiff_snd).mul (hexp.pow 2)).mul
      (hker.comp (hexp.smul contDiff_snd))
  have hpath : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hscale : HasDerivAt (fun t : ℝ => L (ξ + t • v))
      (fderiv ℝ L ξ v) 0 :=
    hL.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have hcore : HasDerivAt (fun t : ℝ => (ξ + t • v) i) (v i) 0 := by
    simpa only [Pi.add_apply, Pi.smul_apply, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (v i)).const_add (ξ i)
  have hstraight : HasDerivAt (fun t : ℝ => x + t • W) W 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const W).const_add x
  let p : ℝ × Plane := (L ξ, x - ξ i)
  let d : ℝ × Plane := (fderiv ℝ L ξ v, W - v i)
  have hpX : HasDerivAt
      (fun t : ℝ => (L (ξ + t • v), X t - (ξ + t • v) i)) d 0 := by
    exact hscale.prodMk (hX.sub hcore)
  have hpstraight : HasDerivAt
      (fun t : ℝ => (L (ξ + t • v), x + t • W - (ξ + t • v) i)) d 0 := by
    exact hscale.prodMk (hstraight.sub hcore)
  have hg := (hG.differentiable (by simp) p).hasFDerivAt
  have hcurveG : HasDerivAt
      (fun t : ℝ => G (L (ξ + t • v), X t - (ξ + t • v) i))
      (fderiv ℝ G p d) 0 := by
    exact hg.comp_hasDerivAt_of_eq 0 hpX (by simp [p, hX0])
  have hstraightG : HasDerivAt
      (fun t : ℝ => G (L (ξ + t • v), x + t • W - (ξ + t • v) i))
      (fderiv ℝ G p d) 0 := by
    exact hg.comp_hasDerivAt_of_eq 0 hpstraight (by simp [p])
  have heq (Y : ℝ → Plane) :
      (fun t : ℝ => translationTestingWeight χ
        (Real.exp (-L (ξ + t • v))) ((ξ + t • v) i) j (Y t)) =
      (fun t : ℝ => G (L (ξ + t • v), Y t - (ξ + t • v) i)) := by
    funext t
    dsimp [G]
    rw [translationTestingWeight_eq_kernel, Real.exp_neg, inv_inv]
  rw [heq X, heq (fun t : ℝ => x + t • W), hstraightG.deriv]
  exact hcurveG

end RadialPower.Matching
