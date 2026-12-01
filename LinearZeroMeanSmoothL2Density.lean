import LinearSmoothCompactLp
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectedLinear.SmoothLp

theorem compactSmooth_integrable (f:compactSmoothSubmodule ℝ) : Integrable (f:ℝ→ℝ) :=
  f.property.2.continuous.integrable_of_hasCompactSupport f.property.1

def compactSmoothIntegral : compactSmoothSubmodule ℝ →ₗ[ℝ] ℝ where
  toFun:=fun f=>∫x,(f:ℝ→ℝ) x
  map_add':=fun f g=>integral_add (compactSmooth_integrable f) (compactSmooth_integrable g)
  map_smul':=fun a f=>integral_smul a (f:ℝ→ℝ)

def zeroMeanSmoothSubmodule : Submodule ℝ (compactSmoothSubmodule ℝ) :=
  LinearMap.ker compactSmoothIntegral

def zeroMeanSmoothToL2 : zeroMeanSmoothSubmodule →ₗ[ℝ] Lp ℝ 2 (volume:Measure ℝ) :=
  (compactSmoothToLp volume 2).comp zeroMeanSmoothSubmodule.subtype

theorem compactSmoothToL2_norm_sq (f:compactSmoothSubmodule ℝ) :
    ‖compactSmoothToLp volume 2 f‖^2=∫x,(f:ℝ→ℝ) x*(f:ℝ→ℝ) x := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [compactSmoothToLp_coeFn volume 2 f] with x hx
  simp only [hx]
  rfl

/-- A genuine normalized large bump has integral one and arbitrarily small
L2 norm. The norm estimate follows from its pointwise bound and actual
integral, without assuming a scaling law or a vanishing norm. -/
theorem exists_unitMass_compactSmooth_small_L2 {ε:ℝ} (hε:0 < ε) :
    ∃b:compactSmoothSubmodule ℝ,(∫x,(b:ℝ→ℝ) x)=1 ∧
      ‖compactSmoothToLp volume 2 b‖ < ε := by
  let R:ℝ:=(ε^2)⁻¹
  have hR:0 < R:=by dsimp [R]; positivity
  let β:ContDiffBump (0:ℝ):=⟨R,2*R,hR,by linarith⟩
  let b:compactSmoothSubmodule ℝ:=⟨β.normed volume,
    β.hasCompactSupport_normed,β.contDiff_normed⟩
  have hmass:(∫x,(b:ℝ→ℝ) x)=1:=β.integral_normed
  have hnon (x:ℝ):0 ≤ (b:ℝ→ℝ) x:=β.nonneg_normed x
  have hbound (x:ℝ):(b:ℝ→ℝ) x ≤ ε^2/2:=by
    have hh:=β.normed_le_div_measure_closedBall_rIn (μ:=volume) x
    change (b:ℝ→ℝ) x ≤ 1/volume.real (closedBall (0:ℝ) R) at hh
    rw [Real.volume_real_closedBall hR.le] at hh
    have he:1/(2*R)=ε^2/2:=by dsimp [R]; field_simp
    rwa [he] at hh
  have hs:Integrable (fun x:ℝ=>(b:ℝ→ℝ) x*(b:ℝ→ℝ) x):=
    (b.property.2.continuous.mul b.property.2.continuous).integrable_of_hasCompactSupport
      b.property.1.mul_right
  have hh:‖compactSmoothToLp volume 2 b‖^2 ≤ ε^2/2:=by
    rw [compactSmoothToL2_norm_sq]
    calc
      _ ≤ ∫x:ℝ,(ε^2/2)*(b:ℝ→ℝ) x := integral_mono hs
        ((compactSmooth_integrable b).const_mul _) (fun x=>
          mul_le_mul_of_nonneg_right (hbound x) (hnon x))
      _ = ε^2/2:=by rw [integral_const_mul,hmass,mul_one]
  refine ⟨b,hmass,?_⟩
  nlinarith only [hh,hε]

/-- Zero-integral smooth compact functions are genuinely dense in L2 on
the line. A normalized large bump removes each approximant's integral at
arbitrarily small L2 cost. -/
theorem zeroMeanSmoothToL2_denseRange : DenseRange zeroMeanSmoothToL2 := by
  apply Metric.denseRange_iff.mpr
  intro f ε hε
  obtain ⟨g,hg⟩:=Metric.denseRange_iff.mp
    (compactSmoothToLp_denseRange (volume:Measure ℝ) 2 (by norm_num)) f (ε/2) (by positivity)
  let I:ℝ:=∫x,(g:ℝ→ℝ) x
  obtain ⟨b,hb,hbn⟩:=exists_unitMass_compactSmooth_small_L2
    (ε:=ε/(2*(|I|+1))) (by positivity)
  let z:compactSmoothSubmodule ℝ:=g-I • b
  have hz:z∈zeroMeanSmoothSubmodule:=by
    change compactSmoothIntegral z=0
    change compactSmoothIntegral (g-I • b)=0
    rw [map_sub,map_smul]
    change I-I*(∫x,(b:ℝ→ℝ) x)=0
    rw [hb,mul_one,sub_self]
  refine ⟨⟨z,hz⟩,?_⟩
  have he:zeroMeanSmoothToL2 ⟨z,hz⟩=
      compactSmoothToLp volume 2 g-I • compactSmoothToLp volume 2 b:=by
    change compactSmoothToLp volume 2 (g-I • b)=_
    rw [map_sub,map_smul]
  have hn:|I| * ‖compactSmoothToLp volume 2 b‖ ≤ ε/2:=by
    have hh:=mul_le_mul_of_nonneg_left hbn.le (abs_nonneg I)
    have hi:0 < |I|+1:=by positivity
    have heps:|I| * (ε/(2*(|I|+1))) ≤ ε/2:=by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have hden:0 < 2*(|I|+1):=by positivity
      have heq:(|I| * (ε/(2*(|I|+1))))*2=ε*|I|/(|I|+1):=by field_simp
      rw [heq]
      apply (div_le_iff₀ hi).mpr
      nlinarith only [hε]
    exact hh.trans heps
  have hdist:dist (compactSmoothToLp volume 2 g) (zeroMeanSmoothToL2 ⟨z,hz⟩) ≤ ε/2:=by
    rw [he,dist_eq_norm,sub_sub_cancel,norm_smul,Real.norm_eq_abs]
    exact hn
  exact (dist_triangle f (compactSmoothToLp volume 2 g) _).trans_lt (by linarith)

end RadialPower.ProjectedLinear.SmoothLp
