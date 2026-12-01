import DiskEndpointInnerUniformTail
import DiskEndpointInnerPhysicalProfiles

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner
local notation "E" => PlanarPDE.Plane

theorem plane_integral_norm (f : ℝ → ℝ) :
    (∫x : E,f ‖x‖)=2*Real.pi*(∫r in Ioi 0,r*f r) := by
  rw [integral_fun_norm_addHaar (volume : Measure E)]
  have hd : Module.finrank ℝ E=2 := by simp [PlanarPDE.Plane]
  rw [hd,PlanarPDE.disk_ball_area (by norm_num : (0:ℝ)≤1)]
  norm_num only [Nat.reduceSub,pow_one,one_pow,mul_one,nsmul_eq_mul,smul_eq_mul]
  ring

theorem radial_L1_of_envelope {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C m : ℝ}
    (hm : 2 < m) (hC : 0 ≤ C)
    (hf : ∀ᶠn in atTop,ContinuousOn (f n) (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hf0 : ∀n,∀r≥0,0 ≤ f n r)
    (hfb : ∀ᶠn in atTop,∀r≥0,f n r ≤ C*(1+r)^(-m))
    (hlim : ∀r≥0,Tendsto (fun n => f n r) atTop (𝓝 (g r))) :
    Tendsto (fun n => ∫r in Ioi 0,r*|f n r-g r|) atTop (𝓝 0) := by
  have hg0 (r : ℝ) (hr : 0 ≤ r) : 0 ≤ g r :=
    ge_of_tendsto (hlim r hr) (Eventually.of_forall fun n => hf0 n r hr)
  have hgb (r : ℝ) (hr : 0 ≤ r) : g r ≤ C*(1+r)^(-m) :=
    le_of_tendsto (hlim r hr) (hfb.mono fun _ hn => hn r hr)
  have ht : Tendsto (fun n => ∫r in Ioi 0,r*|f n r-g r|)
      atTop (𝓝 (∫r : ℝ in Ioi 0,(0:ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (fun r => radialSourceWeight r*((2*C)*(1+r)^(-m)))
    · filter_upwards [hf] with n hn
      exact ((continuousOn_id.mul (hn.sub hg).abs).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [hfb] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr.le (abs_nonneg _))]
      have he : |f n r-g r| ≤ 2*C*(1+r)^(-m) := by
        apply abs_le.mpr
        constructor <;> nlinarith [hf0 n r hr.le,hg0 r hr.le,hn r hr.le,hgb r hr.le]
      exact (mul_le_mul_of_nonneg_left he hr.le).trans
        (mul_le_mul_of_nonneg_right radialSourceWeight_ge_self
          (mul_nonneg (by positivity) (Real.rpow_nonneg (add_nonneg zero_le_one hr.le) _)))
    · exact radial_source_decay_integrable hm (by positivity)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      simpa only [sub_self,abs_zero,mul_zero] using ((hlim r hr.le).sub_const (g r)).abs.const_mul r
  simpa only [integral_zero] using ht

def centralDensity (z : Exponents) (x : E) : ℝ :=
  powerSource (exponentQ z) (centralZ z ‖x‖)/(2*Real.pi*centralJ z)

theorem centralDensity_mass (z : Exponents) : (∫x : E,centralDensity z x)=1 := by
  change (∫x : E,powerSource (exponentQ z) (centralZ z ‖x‖)/(2*Real.pi*centralJ z))=1
  rw [plane_integral_norm (fun r => powerSource (exponentQ z) (centralZ z r)/(2*Real.pi*centralJ z))]
  have he : (fun r => r*(powerSource (exponentQ z) (centralZ z r)/(2*Real.pi*centralJ z))) =
      (fun r => (r*powerSource (exponentQ z) (centralZ z r))/(2*Real.pi*centralJ z)) := by
    funext r; ring
  rw [he,integral_div]
  change 2*Real.pi*(centralJ z/(2*Real.pi*centralJ z))=1
  have hJ : 0 < centralJ z := lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8) (actual_centralJ_lower z)
  field_simp

theorem actual_gaussian_probability_L1 (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    (hN : Tendsto (fun n => centerN (z n)) atTop atTop) :
    Tendsto (fun n => ∫x : E,|centralDensity (z n) x-Real.exp (-‖x‖^2/4)/(4*Real.pi)|)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := actual_uniform_source_envelope z hp hq hr
  let f := fun n r => powerSource (exponentQ (z n)) (centralZ (z n) r)/(2*Real.pi*centralJ (z n))
  let g := fun r : ℝ => Real.exp (-r^2/4)/(4*Real.pi)
  have hJ (n : ℕ) : 0 < centralJ (z n) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<3/8) (actual_centralJ_lower (z n))
  have hf : ∀ᶠn in atTop,ContinuousOn (f n) (Ici 0) :=
    Eventually.of_forall fun n => (actual_source_continuous (z n)).div_const _
  have hg : ContinuousOn g (Ici 0) := by dsimp [g]; fun_prop
  have hf0 (n : ℕ) (r : ℝ) (_hr0 : 0 ≤ r) : 0 ≤ f n r :=
    div_nonneg (powerSource_nonneg _ _) (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (hJ n).le)
  have hb : ∀ᶠn in atTop,∀r≥0,f n r ≤ (4*C/(3*Real.pi))*(1+r)^(-(3:ℝ)) := by
    filter_upwards [hbound] with n hn
    intro r hr0
    apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) Real.pi_pos) (hJ n))).mpr
    have hJl := actual_centralJ_lower (z n)
    have hk : 0 ≤ (1+r)^(-(3:ℝ)) := Real.rpow_nonneg (by linarith) _
    have he : C ≤ (4*C/(3*Real.pi))*(2*Real.pi*centralJ (z n)) := by
      have ht : (4*C/(3*Real.pi))*(2*Real.pi*centralJ (z n)) = (8/3)*C*centralJ (z n) := by field_simp; ring
      rw [ht]
      nlinarith [mul_le_mul_of_nonneg_left hJl hC.le]
    exact (hn r hr0).trans (by nlinarith [mul_le_mul_of_nonneg_right he hk])
  have hτ := actual_tau_tendsto_zero_of_height_infinite z hp hq hr hN
  have hJl := (actual_gaussian_mass_limit z hp hq hr hN).1
  have hlim (r : ℝ) (hr0 : 0 ≤ r) : Tendsto (fun n => f n r) atTop (𝓝 (g r)) := by
    have hs := joint_unweighted_z_source_tendsto _ _ _ hp hq
      (fun n => (centralTau_pos (z n)).le) (by norm_num) hτ
      (fun n => actualNormalizedSolution (z n)) EndpointRadial.gaussianSolution hr0
    have hh := hs.div (hJl.const_mul (2*Real.pi)) (by positivity : 2*Real.pi*(2:ℝ)≠0)
    change Tendsto (fun n => powerSource (exponentQ (z n)) (centralZ (z n) r)/(2*Real.pi*centralJ (z n)))
      atTop (𝓝 (Real.exp (EndpointRadial.gaussianSolution.z r)/(2*Real.pi*2))) at hh
    simpa only [f,g,EndpointRadial.gaussianSolution,one_mul,neg_div,
      show 2*Real.pi*(2:ℝ)=4*Real.pi by ring] using hh
  have he := (radial_L1_of_envelope (by norm_num : (2:ℝ)<3)
    (by positivity : 0 ≤ 4*C/(3*Real.pi)) hf hg hf0 hb hlim).const_mul (2*Real.pi)
  simp only [mul_zero] at he
  apply he.congr
  intro n
  exact (plane_integral_norm (fun r => |f n r-g r|)).symm

end DiskEndpointInner
