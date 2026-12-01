import DiskAllPathMassEndpoints
import DiskCompactRatioOriginalStatement
import DiskPolarIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology

namespace PlanarPDE.DiskAllPath
open RadialPower.DiskCompactRatio RadialPower.Matching RadialShooting

/-- The actual compact-ratio theorem gives its four-error convergence for
a varying ratio in any prescribed positive limiting regime. -/
theorem actual_compact_ratio_error_tendsto (p κ : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) {k : ℝ} (hk : 0 < k)
    (hκ : Tendsto κ atTop (𝓝 k))
    (S : ∀ n, Solution unitDisk (p n) (κ n*p n))
    {e : Plane} (he : ‖e‖ = 1) :
    Tendsto (fun n => compactRatioError (p n) (κ n) (S n) e) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨P,_hP,hP⟩ := original_disk_compact_ratio_uniform_limits
    (by positivity : 0 < k/2) (by linarith : k/2 ≤ k+1) (ε/2) (by positivity)
  have hki : Icc (k/2) (k+1) ∈ 𝓝 k := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hp.eventually_ge_atTop P,hκ.eventually hki] with n hpn hkn
  have hh := hP (p n) (κ n) hpn hkn (S n) e he
  have h0 : 0 ≤ compactRatioError (p n) (κ n) (S n) e := by
    unfold compactRatioError
    positivity
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg h0] using
    hh.trans_lt (by linarith : ε/2 < ε)

/-- Literal two-dimensional source masses in a compact positive ratio
regime. The genuine radial integral identity is supplied internally. -/
theorem actual_compact_ratio_source_masses (p κ : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) {k : ℝ} (hk : 0 < k)
    (hκ : Tendsto κ atTop (𝓝 k))
    (S : ∀ n, Solution unitDisk (p n) (κ n*p n)) :
    Tendsto (fun n => (2*p n*(κ n*p n)/(p n+κ n*p n))*
      (∫x in unitDisk.region,((S n).v x)^(p n))-
        8*Real.pi*Real.exp (1/(1+κ n))) atTop (𝓝 0) ∧
    Tendsto (fun n => (2*p n*(κ n*p n)/(p n+κ n*p n))*
      (∫x in unitDisk.region,((S n).u x)^(κ n*p n))-
        8*Real.pi*Real.exp (κ n/(1+κ n))) atTop (𝓝 0) := by
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖ = 1 := by simp [e]
  have herr := actual_compact_ratio_error_tendsto p κ hp hk hκ S he
  have hfirst : Tendsto (fun n => p n*radialMass (fun r => (rayProfile (S n).v e r)^(p n)) 1-
      radialB (κ n)*Real.exp (1/(1+κ n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) herr
    simp only [Real.norm_eq_abs]
    unfold compactRatioError
    linarith only [abs_nonneg ((S n).u 0-Real.exp (1/(1+κ n))),
      abs_nonneg ((S n).v 0-Real.exp (κ n/(1+κ n))),
      abs_nonneg (p n*radialMass (fun r => (rayProfile (S n).u e r)^(κ n*p n)) 1-
        radialB (κ n)*Real.exp (κ n/(1+κ n)))]
  have hsecond : Tendsto (fun n => p n*radialMass (fun r => (rayProfile (S n).u e r)^(κ n*p n)) 1-
      radialB (κ n)*Real.exp (κ n/(1+κ n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) herr
    simp only [Real.norm_eq_abs]
    unfold compactRatioError
    linarith only [abs_nonneg ((S n).u 0-Real.exp (1/(1+κ n))),
      abs_nonneg ((S n).v 0-Real.exp (κ n/(1+κ n))),
      abs_nonneg (p n*radialMass (fun r => (rayProfile (S n).v e r)^(p n)) 1-
        radialB (κ n)*Real.exp (1/(1+κ n)))]
  have hden : Tendsto (fun n => 1+κ n) atTop (𝓝 (1+k)) := hκ.const_add 1
  have hf : Tendsto (fun n => 4*Real.pi*κ n/(1+κ n))
      atTop (𝓝 (4*Real.pi*k/(1+k))) := by
    have ht := (hκ.const_mul (4*Real.pi)).div hden (by positivity : 1+k ≠ 0)
    change Tendsto (fun n => 4*Real.pi*κ n/(1+κ n)) atTop (𝓝 (4*Real.pi*k/(1+k))) at ht
    exact ht
  have hqt : Tendsto (fun n => κ n*p n) atTop atTop :=
    Filter.Tendsto.pos_mul_atTop hk hκ hp
  have hev : ∀ᶠ n in atTop, 1 < p n ∧ 1 < κ n*p n ∧ 0 < κ n :=
    (hp.eventually_gt_atTop 1).and ((hqt.eventually_gt_atTop 1).and
      (hκ.eventually (lt_mem_nhds hk)))
  have hidentity (n : ℕ) (hn : 1 < p n ∧ 1 < κ n*p n ∧ 0 < κ n)
      (f : Plane → ℝ) (hr : RadialOnDisk f) (a z : ℝ) :
      (2*p n*(κ n*p n)/(p n+κ n*p n))*(∫x in unitDisk.region,(f x)^a)-8*Real.pi*z =
      (4*Real.pi*κ n/(1+κ n))*(p n*radialMass (fun r => (rayProfile f e r)^a) 1-radialB (κ n)*z) := by
    have hi := disk_integral_radial hr he (fun t => t^a) (r := 1) (by norm_num) le_rfl
    change (∫x in unitDisk.region,(f x)^a) = _ at hi
    have hb : radialB (κ n) = 2*(1+1/κ n) :=
      (massRatioParameter_masses globalSolution hn.2.2).2
    rw [hi,hb]
    have hp0 : p n ≠ 0 := (zero_lt_one.trans hn.1).ne'
    have hkn : κ n ≠ 0 := hn.2.2.ne'
    have hpp : 0 < p n := zero_lt_one.trans hn.1
    have hkp : 0 < κ n := hn.2.2
    have hsum : p n+κ n*p n ≠ 0 := by positivity
    have h1k : 1+κ n ≠ 0 := by positivity
    field_simp
    ring
  constructor
  · have ht := hf.mul hfirst
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hev] with n hn
    exact (hidentity n hn (S n).v (DiskAllPositive.actual_disk_radial (S n) hn.1 hn.2.1).2
      (p n) (Real.exp (1/(1+κ n)))).symm
  · have ht := hf.mul hsecond
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [hev] with n hn
    exact (hidentity n hn (S n).u (DiskAllPositive.actual_disk_radial (S n) hn.1 hn.2.1).1
      (κ n*p n) (Real.exp (κ n/(1+κ n)))).symm

end PlanarPDE.DiskAllPath
