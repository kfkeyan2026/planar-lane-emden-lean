import LargeRatioCorrectorActualPohozaev
import RadialEntireUniformDecay
import RadialForcedLinearBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- A genuine power tail dominates the quadratic logarithmic weight. -/
theorem quadratic_logarithmic_boundary_decay {m : ℝ} (hm : 2 < m) :
    Tendsto (fun r:ℝ => r^2*(1+r)^(-m)*(radialLogWeight r)^2) atTop (𝓝 0) := by
  let δ := (m-2)/4
  have hδ : 0 < δ := by dsimp [δ];linarith
  let B := 1+Real.log 3+1/δ
  have hB : 0 ≤ B := by
    have hh : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    dsimp [B]
    positivity
  have he : 2+2*δ-m < 0 := by dsimp [δ];linarith
  have hlim : Tendsto (fun r:ℝ => B^2*r^(2+2*δ-m)) atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (show 0 < -(2+2*δ-m) by linarith)).const_mul (B^2)
    simpa only [neg_neg,mul_zero] using hh
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith) _)) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hw := (radial_weights_power_bound hr hδ).2
    have hw0 := (radialLogWeight_pos hr0.le).le
    have hp : (1+r)^(-m) ≤ r^(-m) :=
      Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
    have hw2 : (radialLogWeight r)^2 ≤ (B*r^δ)^2 := by
      exact pow_le_pow_left₀ hw0 hw 2
    calc
      _ ≤ r^2*r^(-m)*(B*r^δ)^2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp (sq_nonneg r)) hw2 (sq_nonneg _)
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hr0.le _))
      _ = B^2*r^(2+2*δ-m) := by
        calc
          _ = B^2*(r^(2:ℝ)*r^(-m)*(r^δ)^2) := by rw [Real.rpow_two];ring
          _ = B^2*(r^(2-m)*r^(δ*2)) := by
            rw [←Real.rpow_add hr0,←Real.rpow_natCast (r^δ) 2,←Real.rpow_mul hr0.le]
            rfl
          _ = _ := by rw [←Real.rpow_add hr0];congr 2;ring

/-- The genuine profile and corrector bounds remove the boundary term of
the first-order Pohozaev identity at infinity, at each finite-mass shape. -/
theorem actual_corrector_pohozaev_potential_boundary {s : ℝ}
    (hs : s ∈ finiteMassParameters globalSolution) {κ : ℝ} (hκ : 1 ≤ κ) :
    Tendsto (fun r:ℝ => r^2*correctorPohozaevPotential (globalSolution s) hs κ r)
      atTop (𝓝 0) := by
  let sol := globalSolution s
  let L := firstCorrector sol hs κ
  obtain ⟨CU,hCU,hU⟩ := sol.profile_logarithmic_bound hs
  obtain ⟨CL,hCL,hL⟩ := L.log_growth hs
    (correctorForcingX_continuous sol) (correctorForcingY_continuous sol κ)
    (sol.corrector_forcing_integrable hs κ).1 (sol.corrector_forcing_integrable hs κ).2
  have hmass := shooting_masses_identity globalSolution hs
  let m := (2+min (shootingMassA globalSolution s) (shootingMassB globalSolution s))/2
  have hm : 2 < m := by dsimp [m];have hh := lt_min hmass.1 hmass.2.1;linarith
  have hmA : m < shootingMassA globalSolution s := by
    dsimp [m]
    linarith [min_le_left (shootingMassA globalSolution s) (shootingMassB globalSolution s)]
  have hmB : m < shootingMassB globalSolution s := by
    dsimp [m]
    linarith [min_le_right (shootingMassA globalSolution s) (shootingMassB globalSolution s)]
  obtain ⟨C,hC,hdec⟩ := entire_uniform_source_decay globalSolution hs hs (by linarith : 0 ≤ m) hmA hmB
  let K := CL+CU^2+CU+1
  have hK : 0 < K := by dsimp [K];positivity
  have hp (r:ℝ) (hr:0≤r) :
      |correctorPohozaevPotential sol hs κ r| ≤ C*K*(1+r)^(-m)*(radialLogWeight r)^2 := by
    let W := radialLogWeight r
    have hW : 1 ≤ W := radialLogWeight_ge_one hr
    have hW0 : 0 ≤ W := by linarith
    have hU' := hU r hr
    have hL' := hL r hr
    have hu : |sol.u r| ≤ CU*W := by linarith [abs_nonneg (sol.v r)]
    have hv : |sol.v r| ≤ CU*W := by linarith [abs_nonneg (sol.u r)]
    have hx : |L.X r| ≤ CL*W := by linarith [abs_nonneg (L.Y r)]
    have hy : |L.Y r| ≤ CL*W := by linarith [abs_nonneg (L.X r)]
    have hu2 : (sol.u r)^2 ≤ CU^2*W^2 := by
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg (sol.u r)) hu 2
    have hv2 : (sol.v r)^2 ≤ CU^2*W^2 := by
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg (sol.v r)) hv 2
    have hκ0 : 0 < κ := zero_lt_one.trans_le hκ
    have hdiv : (sol.u r)^2/(2*κ) ≤ (sol.u r)^2 := by
      apply (div_le_iff₀ (by positivity : 0<2*κ)).mpr
      nlinarith [sq_nonneg (sol.u r)]
    have hdiv' : |sol.u r-1|/κ ≤ |sol.u r|+1 := by
      apply (div_le_iff₀ hκ0).mpr
      have hh := abs_sub (sol.u r) 1
      norm_num at hh
      nlinarith [abs_nonneg (sol.u r)]
    have hvP : |L.Y r-(sol.v r)^2/2+sol.v r-1| ≤ K*W^2 := by
      have hh1 := abs_sub (L.Y r-(sol.v r)^2/2+sol.v r) 1
      have hh2 := abs_add_le (L.Y r-(sol.v r)^2/2) (sol.v r)
      have hh3 := abs_sub (L.Y r) ((sol.v r)^2/2)
      rw [abs_of_nonneg (by positivity : 0≤(sol.v r)^2/2)] at hh3
      norm_num only [abs_one] at hh1
      dsimp [K]
      nlinarith [mul_nonneg hCL.le (show 0≤W^2-W by nlinarith),
        mul_nonneg hCU.le (show 0≤W^2-W by nlinarith)]
    have huP : |L.X r-(sol.u r)^2/(2*κ)+(sol.u r-1)/κ| ≤ K*W^2 := by
      have hh1 := abs_add_le (L.X r-(sol.u r)^2/(2*κ)) ((sol.u r-1)/κ)
      have hh2 := abs_sub (L.X r) ((sol.u r)^2/(2*κ))
      have hh' : |L.X r-(sol.u r)^2/(2*κ)+(sol.u r-1)/κ| ≤
          |L.X r|+(sol.u r)^2/(2*κ)+|sol.u r-1|/κ := by
        rw [abs_div,abs_of_pos hκ0] at hh1
        rw [abs_of_nonneg (by positivity : 0≤(sol.u r)^2/(2*κ))] at hh2
        linarith
      dsimp [K]
      nlinarith [mul_nonneg hCL.le (show 0≤W^2-W by nlinarith),
        mul_nonneg hCU.le (show 0≤W^2-W by nlinarith)]
    have hd := hdec s ⟨le_rfl,le_rfl⟩ r hr
    have heU := Real.exp_pos (sol.u r)
    have heV := Real.exp_pos (sol.v r)
    calc
      _ ≤ Real.exp (sol.v r)*|L.Y r-(sol.v r)^2/2+sol.v r-1|+
          Real.exp (sol.u r)*|L.X r-(sol.u r)^2/(2*κ)+(sol.u r-1)/κ| := by
        have hh := abs_add_le (Real.exp (sol.v r)*(L.Y r-(sol.v r)^2/2+sol.v r-1))
          (Real.exp (sol.u r)*(L.X r-(sol.u r)^2/(2*κ)+(sol.u r-1)/κ))
        rw [abs_mul,abs_mul,abs_of_pos heV,abs_of_pos heU] at hh
        exact hh
      _ ≤ (Real.exp (sol.u r)+Real.exp (sol.v r))*(K*W^2) := by
        nlinarith [mul_le_mul_of_nonneg_left hvP heV.le,mul_le_mul_of_nonneg_left huP heU.le]
      _ ≤ C*(1+r)^(-m)*(K*W^2) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by ring
  have hlim := (quadratic_logarithmic_boundary_decay hm).const_mul (C*K)
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using hlim)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg r)]
  have hh := mul_le_mul_of_nonneg_left (hp r hr) (sq_nonneg r)
  exact hh.trans_eq (by ring)

end RadialShooting.LargeRatioCorrector
