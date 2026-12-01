import LinearFixedCutoffDerivatives
import NonlinearSpatialClassicalSobolev

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter InnerProductSpace
open scoped Topology ContDiff

namespace RadialPower.TransportCorrection

open ProjectedLinear Residual.Spatial

local notation "E" => EuclideanSpace ℝ (Fin 2)

def transportCommutator (ζ f : E → ℝ) (i : Fin 2) (x : E) : ℝ :=
  -cutoffCommutator ζ (classicalPartial f i) x

theorem transportCommutator_eq (ζ f : E → ℝ) (i : Fin 2) (x : E) :
    transportCommutator ζ f i x =
      2 * fderiv ℝ (classicalPartial f i) x (gradient ζ x) +
        Laplacian.laplacian ζ x * classicalPartial f i x := by
  simp only [transportCommutator, cutoffCommutator, neg_neg]

theorem spatial_laplacian_commutator {ζ f : E → ℝ} {x : E}
    (hζ : ContDiffAt ℝ 2 ζ x) (hf : ContDiffAt ℝ 3 f x) (i : Fin 2) :
    ζ x * classicalPartial (fun y => -Laplacian.laplacian f y) i x =
      -Laplacian.laplacian (fun y => ζ y * classicalPartial f i y) x +
        transportCommutator ζ f i x := by
  have hpartial : ContDiffAt ℝ 2 (classicalPartial f i) x := by
    unfold classicalPartial
    exact
      (hf.fderiv_right (m := 2) (by norm_num)).clm_apply
        (contDiffAt_const :
          ContDiffAt ℝ 2 (fun _ : E => EuclideanSpace.single i (1 : ℝ)) x)
  have hcomm :
      Laplacian.laplacian (classicalPartial f i) x =
        fderiv ℝ (Laplacian.laplacian f) x
          (EuclideanSpace.single i (1 : ℝ)) := by
    unfold classicalPartial
    exact hf.laplacian_fderiv_apply (EuclideanSpace.single i (1 : ℝ))
  have hneg :
      classicalPartial (fun y => -Laplacian.laplacian f y) i x =
        -Laplacian.laplacian (classicalPartial f i) x := by
    change
      fderiv ℝ (-(Laplacian.laplacian f)) x
          (EuclideanSpace.single i (1 : ℝ)) =
        -Laplacian.laplacian (classicalPartial f i) x
    rw [fderiv_neg, neg_apply, ← hcomm]
  have hprod :
      Laplacian.laplacian (fun y => ζ y * classicalPartial f i y) x =
        ζ x * Laplacian.laplacian (classicalPartial f i) x +
          2 * fderiv ℝ (classicalPartial f i) x (gradient ζ x) +
          Laplacian.laplacian ζ x * classicalPartial f i x := by
    simpa only [smul_eq_mul] using hζ.laplacian_fun_smul hpartial
  rw [hneg, hprod, transportCommutator_eq]
  ring

theorem transportCommutator_zero_of_constant_germ
    (ζ f : E → ℝ) (i : Fin 2) (x : E) (c : ℝ)
    (hζ : ζ =ᶠ[𝓝 x] (fun _ => c)) :
    transportCommutator ζ f i x = 0 := by
  have hD : fderiv ℝ ζ x = 0 := by
    simpa using hζ.fderiv_eq
  have hL : Laplacian.laplacian ζ x = 0 := by
    simpa using (laplacian_congr_nhds hζ).eq_of_nhds
  simp [transportCommutator, cutoffCommutator, gradient, hD, hL]

theorem translated_transportCommutator_zero {χ : E → ℝ} {d R : ℝ}
    (hin : ∀ y, ‖y‖ < d → χ y = 1)
    (hout : ∀ y, R ≤ ‖y‖ → χ y = 0)
    (ξ x : E) (hx : ‖x - ξ‖ < d ∨ R < ‖x - ξ‖)
    (f : E → ℝ) (i : Fin 2) :
    transportCommutator (fun y => χ (y - ξ)) f i x = 0 := by
  unfold transportCommutator
  rw [fixed_cutoff_commutator_zero hin hout ξ x hx (classicalPartial f i)]
  exact neg_zero

theorem transportCommutator_pair_bound {ζ f g : E → ℝ} {x : E} {K : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hζ : 2 * ‖fderiv ℝ ζ x‖ + |Laplacian.laplacian ζ x| ≤ K)
    (i : Fin 2) :
    |transportCommutator ζ f i x| + |transportCommutator ζ g i x| ≤
      K * (‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ +
        ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 2 g x‖) := by
  have hfval : |classicalPartial f i x| ≤ ‖fderiv ℝ f x‖ := by
    simpa only [Real.norm_eq_abs] using classicalPartial_norm_le f i x
  have hgval : |classicalPartial g i x| ≤ ‖fderiv ℝ g x‖ := by
    simpa only [Real.norm_eq_abs] using classicalPartial_norm_le g i x
  have hfder :
      ‖fderiv ℝ (classicalPartial f i) x‖ ≤
        ‖iteratedFDeriv ℝ 2 f x‖ :=
    classicalPartial_fderiv_norm_le hf i
  have hgder :
      ‖fderiv ℝ (classicalPartial g i) x‖ ≤
        ‖iteratedFDeriv ℝ 2 g x‖ :=
    classicalPartial_fderiv_norm_le hg i
  have hT :
      |classicalPartial f i x| + |classicalPartial g i x| +
          ‖fderiv ℝ (classicalPartial f i) x‖ +
          ‖fderiv ℝ (classicalPartial g i) x‖ ≤
        ‖fderiv ℝ f x‖ + ‖fderiv ℝ g x‖ +
          ‖iteratedFDeriv ℝ 2 f x‖ + ‖iteratedFDeriv ℝ 2 g x‖ := by
    linarith
  simpa only [transportCommutator, abs_neg] using
    cutoffCommutator_pair_bound ζ (classicalPartial f i)
      (classicalPartial g i) x hζ hT

end RadialPower.TransportCorrection
