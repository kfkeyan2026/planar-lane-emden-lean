import LinearMatchedDilationBounds
import LinearActualCenterLimits
import LinearBoundaryFluxBound
import BoundedGapSymmetricTail
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open RadialPower.ProjectionCell RadialPower.Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem scalar_matched_circle_values_limit {k₀ k₁ m l u H R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hH:0≤H) (hR:0<R)
    {p κ t ell:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    (hκ:Tendsto κ atTop (𝓝 (1:ℝ))) (hκI:∀n,κ n∈Icc k₀ k₁)
    (ht:∀n,|t n|≤H) (hell:∀n,|ell n|≤H)
    (hp1:∀n,1<p n) (hq1:∀n,1<κ n*p n) (ξ:ℕ→E) :
    Tendsto (fun n=>matchedDilationU (p n) (κ n) (hp1 n) (hq1 n)
      (t n) (ell n) (ξ n) (physicalCircle (ξ n) R 0)+
      matchedDilationV (p n) (κ n) (hp1 n) (hq1 n)
      (t n) (ell n) (ξ n) (physicalCircle (ξ n) R 0)) atTop
      (𝓝 (-8*Real.exp (1/2:ℝ))) := by
  have h:=actual_dilation_sphere_weights_limit hJ hk₀ hk hm hH hR hp hκ hκI
    zero_lt_one ht hell hp1 hq1 ξ
  have hh:=h.1.add h.2
  simp only [BoundedGap.actual_radial_masses_at_one.1,BoundedGap.actual_radial_masses_at_one.2,
    translationCoefficientU,translationCoefficientV,div_one,one_add_one_eq_two] at hh
  convert! hh using 1; ring

/-- The true finite-p dilation normal derivatives are O(1/p), so a
vanishing moving-circle trace pays the factor p in the exact identity. -/
theorem matched_dilation_boundary_pair_vanish {k₀ k₁ m l u H R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hH:0≤H) (hR:0<R)
    {p κ t ell trace:ℕ→ℝ} (hp:Tendsto p atTop atTop)
    (hκI:∀n,κ n∈Icc k₀ k₁)
    (ht:∀n,|t n|≤H) (hell:∀n,|ell n|≤H)
    (hp1:∀n,1<p n) (hq1:∀n,1<κ n*p n)
    (ξ:ℕ→E) (w:ℕ→E→ℝ)
    (htrace:Tendsto trace atTop (𝓝 0)) (htn:∀n,0≤trace n)
    (hwb:∀n θ,|w n (physicalCircle (ξ n) R θ)|≤trace n) :
    let Su:=fun n=>matchedDilationU (p n) (κ n) (hp1 n) (hq1 n) (t n) (ell n) (ξ n)
    let Sv:=fun n=>matchedDilationV (p n) (κ n) (hp1 n) (hq1 n) (t n) (ell n) (ξ n)
    Tendsto (fun n=>p n*(∫θ in -Real.pi..Real.pi,R*
      (w n (physicalCircle (ξ n) R θ)*fderiv ℝ (Sv n) (physicalCircle (ξ n) R θ) (physicalNormal θ)+
       w n (physicalCircle (ξ n) R θ)*fderiv ℝ (Su n) (physicalCircle (ξ n) R θ) (physicalNormal θ))))
      atTop (𝓝 0) := by
  intro Su Sv
  obtain ⟨P,C,D,_hP,_hC,hD,hbound⟩:=uniform_matched_dilation_bounds hJ hk₀ hk hm hH hR
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _=>norm_nonneg _))
    (g:=fun n=>(4*Real.pi*R*D)*trace n)
  · filter_upwards [hp.eventually_ge_atTop P] with n hn
    have hh:=physical_boundary_pair_estimate hR.le
      (mul_nonneg (by norm_num : (0:ℝ)≤2) (htn n)) (div_nonneg hD.le (zero_lt_one.trans (hp1 n)).le)
      (u:=w n) (v:=w n) (Su:=Su n) (Sv:=Sv n)
      (fun θ=>by linarith [hwb n θ])
      (((hbound (p n) (κ n) hn (hκI n)).2.2 (hp1 n) (hq1 n)
        (t n) (ell n) (ht n) (hell n) (ξ n)).2)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (zero_lt_one.trans (hp1 n))]
    exact (mul_le_mul_of_nonneg_left hh (zero_lt_one.trans (hp1 n)).le).trans_eq (by
      field_simp [(zero_lt_one.trans (hp1 n)).ne']; ring)
  · simpa only [mul_zero] using htrace.const_mul (4*Real.pi*R*D)

end PlanarArxiv.GroundStateEnergy
