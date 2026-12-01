import RadialShootingParameterUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology Uniformity
noncomputable section

namespace RadialShooting

lemma exp_quotient_linear_error {x y A h B E Z : ℝ}
    (hx : x ≤ A) (hy : y ≤ A) (hh : h ≠ 0)
    (hd : |y-x| ≤ |h| * B) (hq : |(y-x)/h-Z| ≤ E*|h|) :
    |(Real.exp y-Real.exp x)/h-Real.exp x*Z| ≤ Real.exp A*(B^2+E)*|h| := by
  have hrem := exp_quotient_remainder (h := h) hx hy
  have hsq : |y-x|^2/|h| ≤ B^2*|h| := by
    apply (div_le_iff₀ (abs_pos.mpr hh)).mpr
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hd 2
    nlinarith [sq_abs h]
  have hrem' : |(Real.exp y-Real.exp x)/h-Real.exp x*((y-x)/h)| ≤
      Real.exp A*B^2*|h| := by
    have hm := mul_le_mul_of_nonneg_left hsq (Real.exp_pos A).le
    rw [← mul_div_assoc] at hm
    exact hrem.trans (by simpa only [mul_assoc] using hm)
  have hco : Real.exp x*|(y-x)/h-Z| ≤ Real.exp A*(E*|h|) :=
    mul_le_mul (Real.exp_le_exp.mpr hx) hq (abs_nonneg _) (Real.exp_pos A).le
  have he : (Real.exp y-Real.exp x)/h-Real.exp x*Z =
      ((Real.exp y-Real.exp x)/h-Real.exp x*((y-x)/h))+
        Real.exp x*((y-x)/h-Z) := by ring
  rw [he]
  have ht := abs_add_le ((Real.exp y-Real.exp x)/h-Real.exp x*((y-x)/h))
    (Real.exp x*((y-x)/h-Z))
  rw [abs_mul,abs_of_pos (Real.exp_pos _)] at ht
  nlinarith

def quotientSourceU (family : ∀ s : ℝ, Solution s) (s h r : ℝ) : ℝ :=
  (-Real.exp ((family (s+h)).v r)- -Real.exp ((family s).v r))/h

def quotientSourceV (family : ∀ s : ℝ, Solution s) (s h r : ℝ) : ℝ :=
  (-Real.exp ((family s).u r)- -Real.exp ((family (s+h)).u r))/h

theorem quotient_source_error (family : ∀ s : ℝ, Solution s)
    {s h R : ℝ} (hh0 : h ≠ 0) (hh : |h| ≤ 1) (hR : 0 ≤ R) :
    ∀ t ∈ Icc 0 R,
      |quotientSourceU family s h t-Real.exp ((family s).v t)*parameterQ family s t| ≤
        (1+Real.exp (s+1))*(Real.exp ((1+Real.exp (s+1))*R^2)^2+
          shootingErrorConstant s R)*|h| ∧
      |quotientSourceV family s h t-Real.exp ((family s).u t)*parameterP family s t| ≤
        (1+Real.exp (s+1))*(Real.exp ((1+Real.exp (s+1))*R^2)^2+
          shootingErrorConstant s R)*|h| := by
  intro t ht
  let K := Real.exp ((1+Real.exp (s+1))*R^2)
  let E := shootingErrorConstant s R
  have hs : s ≤ s+1 := by linarith
  have hsh : s+h ≤ s+1 := by linarith [le_abs_self h]
  have hb := (family s).decrease_and_tendsto.2.2.1 t ht.1
  have ho := (family (s+h)).decrease_and_tendsto.2.2.1 t ht.1
  have hraw := solution_lipschitz (family s) (family (s+h)) hs hsh ht.1
  simp only [add_sub_cancel_left] at hraw
  have hexp : Real.exp ((1+Real.exp (s+1))*t^2) ≤ K := by
    dsimp [K]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [ht.1,ht.2]
  have hraw' := hraw.trans (mul_le_mul_of_nonneg_left hexp (abs_nonneg h))
  have hUraw : |(family (s+h)).u t-(family s).u t| ≤ |h| * K := by
    linarith [abs_nonneg ((family (s+h)).v t-(family s).v t)]
  have hVraw : |(family (s+h)).v t-(family s).v t| ≤ |h| * K := by
    linarith [abs_nonneg ((family (s+h)).u t-(family s).u t)]
  have herr := (quotient_parameter_error family (s := s) hh0 hh ht.1).trans
    (mul_le_mul_of_nonneg_right (shootingErrorConstant_mono (s := s) ht.1 ht.2) (abs_nonneg h))
  have hPU : |((family (s+h)).u t-(family s).u t)/h-parameterP family s t| ≤ E*|h| :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans herr
  have hQV : |((family (s+h)).v t-(family s).v t)/h- -parameterQ family s t| ≤ E*|h| := by
    have he : ((family (s+h)).v t-(family s).v t)/h- -parameterQ family s t =
        -(quotientV family s h t-parameterQ family s t) := by dsimp [quotientV]; ring
    rw [he,abs_neg]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans herr
  have hU := exp_quotient_linear_error (hb.1.trans hs) (ho.1.trans hsh) hh0 hUraw hPU
  have hV := exp_quotient_linear_error hb.2 ho.2 hh0 hVraw hQV
  rw [Real.exp_zero,one_mul] at hV
  have hc : 0 ≤ (K^2+E)*|h| := by
    exact mul_nonneg (add_nonneg (sq_nonneg _) (shootingErrorConstant_nonneg _ _)) (abs_nonneg _)
  constructor
  · have he : quotientSourceU family s h t-Real.exp ((family s).v t)*parameterQ family s t =
        -((Real.exp ((family (s+h)).v t)-Real.exp ((family s).v t))/h-
          Real.exp ((family s).v t)* -parameterQ family s t) := by dsimp [quotientSourceU]; ring
    rw [he,abs_neg]
    exact hV.trans (by dsimp [E,K] at *; nlinarith [mul_nonneg (Real.exp_pos (s+1)).le hc])
  · have he : quotientSourceV family s h t-Real.exp ((family s).u t)*parameterP family s t =
        (Real.exp ((family (s+h)).u t)-Real.exp ((family s).u t))/h-
          Real.exp ((family s).u t)*parameterP family s t := by dsimp [quotientSourceV]; ring
    rw [he]
    exact hU.trans (by dsimp [E,K] at *; nlinarith)

lemma volterra_integral_tendsto_of_error {F : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {R C : ℝ}
    (hR : 0 < R) (hF : ∀ h, ContinuousOn (F h) (Icc 0 R))
    (hf : ContinuousOn f (Icc 0 R))
    (herr : ∀ᶠ h : ℝ in 𝓝[≠] 0, ∀ t ∈ Icc 0 R, |F h t-f t| ≤ C*|h|) :
    Tendsto (fun h => ∫ t in 0..R, (t*Real.log (R/t))*F h t) (𝓝[≠] 0)
      (𝓝 (∫ t in 0..R, (t*Real.log (R/t))*f t)) := by
  have hlim : Tendsto (fun h : ℝ => R*(R*C*|h|)) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (((continuous_abs.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds).const_mul
      (R*C)).const_mul R
  have hzero : Tendsto (fun h => (∫ t in 0..R, (t*Real.log (R/t))*F h t)-
      (∫ t in 0..R, (t*Real.log (R/t))*f t)) (𝓝[≠] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [herr] with h hh
    have hki : ContinuousOn (fun t => t*Real.log (R/t)) (Icc 0 R) :=
      (radial_log_kernel_continuous hR).continuousOn
    have hfi : IntervalIntegrable (fun t => (t*Real.log (R/t))*F h t) volume 0 R :=
      (hki.mul (hF h)).intervalIntegrable_of_Icc hR.le
    have hgi : IntervalIntegrable (fun t => (t*Real.log (R/t))*f t) volume 0 R :=
      (hki.mul hf).intervalIntegrable_of_Icc hR.le
    rw [← intervalIntegral.integral_sub hfi hgi]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := R) (C := R*C*|h|) (f := fun t =>
        (t*Real.log (R/t))*F h t-(t*Real.log (R/t))*f t) (fun t ht => ?_)
    · simpa only [sub_zero,abs_of_pos hR,mul_comm (R*C*|h|) R] using hnorm
    · have ht' : t ∈ Icc 0 R := by
        rw [uIoc_of_le hR.le] at ht
        exact ⟨ht.1.le,ht.2⟩
      rw [← mul_sub, norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (radial_log_kernel_bound hR ht').1]
      have hb := mul_le_mul (radial_kernel_le_radius hR ht') (hh t ht')
        (abs_nonneg _) hR.le
      simpa only [mul_assoc] using hb
  simpa only [sub_add_cancel,zero_add] using hzero.add_const
    (∫ t in 0..R, (t*Real.log (R/t))*f t)

theorem parameter_volterra (family : ∀ s : ℝ, Solution s) (s : ℝ)
    {r : ℝ} (hr : 0 < r) :
    parameterP family s r = 1+∫ t in 0..r,
      (t*Real.log (r/t))*(Real.exp ((family s).v t)*parameterQ family s t) ∧
    parameterQ family s r = ∫ t in 0..r,
      (t*Real.log (r/t))*(Real.exp ((family s).u t)*parameterP family s t) := by
  have hc := parameter_derivatives_continuous family s
  have hIu : Tendsto (fun h => ∫ t in 0..r, (t*Real.log (r/t))*quotientSourceU family s h t)
      (𝓝[≠] 0) (𝓝 (∫ t in 0..r, (t*Real.log (r/t))*
        (Real.exp ((family s).v t)*parameterQ family s t))) := by
    apply volterra_integral_tendsto_of_error hr
    · intro h
      exact (((family (s+h)).equation_u.continuous_source.sub
        (family s).equation_u.continuous_source).div_const h).mono (fun t ht => ht.1)
    · exact ((Real.continuous_exp.comp_continuousOn (family s).equation_v.continuous).mul hc.2).mono (fun t ht => ht.1)
    · filter_upwards [eventually_small_displacement] with h hh
      exact fun t ht => (quotient_source_error family (s := s) hh.1 hh.2 hr.le t ht).1
  have hIv : Tendsto (fun h => ∫ t in 0..r, (t*Real.log (r/t))*quotientSourceV family s h t)
      (𝓝[≠] 0) (𝓝 (∫ t in 0..r, (t*Real.log (r/t))*
        (Real.exp ((family s).u t)*parameterP family s t))) := by
    apply volterra_integral_tendsto_of_error hr
    · intro h
      exact (((family s).equation_v.continuous_source.sub
        (family (s+h)).equation_v.continuous_source).div_const h).mono (fun t ht => ht.1)
    · exact ((Real.continuous_exp.comp_continuousOn (family s).equation_u.continuous).mul hc.1).mono (fun t ht => ht.1)
    · filter_upwards [eventually_small_displacement] with h hh
      exact fun t ht => (quotient_source_error family (s := s) hh.1 hh.2 hr.le t ht).2
  have heU : (fun h => quotientU family s h r) =ᶠ[𝓝[≠] 0]
      (fun h => 1+∫ t in 0..r, (t*Real.log (r/t))*quotientSourceU family s h t) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : h ≠ 0 := by simpa using hh
    have hv := (((family (s+h)).equation_u.sub (family s).equation_u).div_const h).volterra hr
    simpa only [quotientU,quotientSourceU,(family (s+h)).initial_u,(family s).initial_u,
      add_sub_cancel_left,div_self hh0] using hv
  have heV : (fun h => quotientV family s h r) =ᶠ[𝓝[≠] 0]
      (fun h => ∫ t in 0..r, (t*Real.log (r/t))*quotientSourceV family s h t) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hv := (((family s).equation_v.sub (family (s+h)).equation_v).div_const h).volterra hr
    simpa only [quotientV,quotientSourceV,(family s).initial_v,(family (s+h)).initial_v,
      sub_self,zero_div,zero_add] using hv
  have hlim := quotient_tendsto_parameter_derivatives (family := family) (s := s) hr.le
  exact ⟨tendsto_nhds_unique hlim.1 ((hIu.const_add 1).congr' heU.symm),
    tendsto_nhds_unique hlim.2 (hIv.congr' heV.symm)⟩

end RadialShooting

#print axioms RadialShooting.quotient_source_error
#print axioms RadialShooting.volterra_integral_tendsto_of_error
#print axioms RadialShooting.parameter_volterra
