import PaperLogInverseGradientConvergence
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
namespace PlanarArxiv.LogInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "B" => (E →ᵇ ℝ)

theorem weighted_bcf_source_envelope (m C:ℝ) (hC:0 ≤ C)
    {b:E→ℝ} (hb:∀z,|b z| ≤ C*(1+‖z‖)^(-m)) (f:B) (z:E) :
    |b z*(ell z*f z)| ≤ (C*‖f‖)*(1+‖z‖)^(-m)*ell z := by
  have he:0 ≤ ell z:=(zero_le_one: (0:ℝ)≤1).trans (one_le_ell z)
  have hnorm:|f z| ≤ ‖f‖:=by
    simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm f z
  rw [abs_mul,abs_mul,abs_of_nonneg he]
  calc
    |b z| * (ell z*|f z|) ≤ (C*(1+‖z‖)^(-m))*(ell z*‖f‖) :=
      mul_le_mul (hb z) (mul_le_mul_of_nonneg_left hnorm he)
        (mul_nonneg he (abs_nonneg _)) (mul_nonneg hC (Real.rpow_nonneg (by positivity) _))
    _ = _ := by ring

/-- The center gradient of the actual potential defines a bounded linear
observation on the logarithmic norm space. No derivative of a BCF is taken. -/
theorem gradientObservation_exists (m C:ℝ) (hm:2 < m) (hC:0 ≤ C)
    (b:E→ℝ) (hb:AEStronglyMeasurable b volume)
    (hd:∀z,|b z| ≤ C*(1+‖z‖)^(-m)) :
    ∃L:B→L[ℝ]E,∀f,L f=bridgeGradient (fun z=>b z*(ell z*f z)) := by
  let src:=fun (f:B) z=>b z*(ell z*f z)
  have hs (f:B):AEStronglyMeasurable (src f) volume:=
    hb.mul (continuous_ell.mul f.continuous).aestronglyMeasurable
  have henv (f:B):∀ᵐ z ∂volume,|src f z| ≤ (C*‖f‖)*(1+‖z‖)^(-m)*ell z:=
    Filter.Eventually.of_forall (weighted_bcf_source_envelope m C hC hd f)
  let I:=fun (f:B) z=>(src f z*(‖z‖^2)⁻¹) • z
  have hi (f:B):Integrable (I f):=integrable_bridgeGradient m (C*‖f‖) hm
    (mul_nonneg hC (norm_nonneg f)) (src f) (hs f) (henv f)
  have hadd (f g:B):I (f+g)=fun z=>I f z+I g z:=by
    funext z
    simp only [I,src,BoundedContinuousFunction.add_apply,mul_add,add_mul,add_smul]
  have hsmul (c:ℝ) (f:B):I (c • f)=fun z=>c • I f z:=by
    funext z
    simp only [I,src,BoundedContinuousFunction.smul_apply,smul_eq_mul,smul_smul]
    congr 1
    ring
  let L:B→ₗ[ℝ]E:=
    { toFun:=fun f=>bridgeGradient (src f)
      map_add':=by
        intro f g
        change (1/(2*Real.pi)) • (∫z,I (f+g) z)=
          (1/(2*Real.pi)) • (∫z,I f z)+(1/(2*Real.pi)) • (∫z,I g z)
        rw [hadd,integral_add (hi f) (hi g),smul_add]
      map_smul':=by
        intro c f
        change (1/(2*Real.pi)) • (∫z,I (c • f) z)=
          c • ((1/(2*Real.pi)) • (∫z,I f z))
        rw [hsmul,integral_smul,smul_comm] }
  obtain ⟨K,_hK,hbound⟩:=bridgeGradient_norm_bound m hm
  have hL (f:B):‖L f‖ ≤ (K*C)*‖f‖:=by
    change ‖bridgeGradient (src f)‖ ≤ (K*C)*‖f‖
    simpa only [mul_assoc] using hbound (C*‖f‖) (src f)
      (mul_nonneg hC (norm_nonneg f)) (hs f) (henv f)
  exact ⟨L.mkContinuous (K*C) hL,fun _=>rfl⟩

end PlanarArxiv.LogInverse
