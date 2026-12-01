import LargeRatioCorrectorMomentTransfer
import LargeRatioCorrectorExponentialTail
import LargeRatioCorrectorUEnergyBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.LargeRatioCorrector

/-- Genuine uniform moment remainders obtained by integrating the
pointwise logarithmic tail. All three improper integrals remain literal. -/
theorem logarithmic_tail_moment_bounds {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∃C:ℝ,0<C ∧ ∀(w:ℝ→ℝ) (b d:ℝ),2<b → b≤4 → |d|≤D →
      (∀r>0,w r≤0) →
      IntegrableOn (fun r => r*Real.exp (w r)) (Ioi 0) →
      IntegrableOn (fun r => r*Real.log r*Real.exp (w r)) (Ioi 0) →
      IntegrableOn (fun r => r*(Real.exp (w r)*w r)) (Ioi 0) →
      (∀r≥1,|w r+b*Real.log r-d|≤K/r^2) →
      |(∫r in Ioi (0:ℝ),r*Real.exp (w r))-Real.exp d/(b-2)|≤C ∧
      |(∫r in Ioi (0:ℝ),r*Real.log r*Real.exp (w r))-Real.exp d/(b-2)^2|≤C ∧
      |(∫r in Ioi (0:ℝ),r*(Real.exp (w r)*w r))-
        (d*Real.exp d/(b-2)-b*Real.exp d/(b-2)^2)|≤C := by
  let B := Real.exp (D+K)*K
  let H := B*(D+5)
  have hB : 0 ≤ B := by dsimp [B];positivity
  have hH : 0 ≤ H := by dsimp [H];positivity
  refine ⟨2+B+H,by positivity,?_⟩
  intro w b d hb hb4 hd hw hfi hli hei ht
  let m := b-2
  have hm : 0 < m := by dsimp [m];linarith
  obtain ⟨hpowi,hlogi,hpow,hlog⟩ := power_log_tail_moments hm
  let p := fun r:ℝ => r^(-1-m)
  have hmodel (r:ℝ) (hr:1≤r) : r*(Real.exp d*r^(-b))=Real.exp d*p r := by
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    dsimp [p,m]
    rw [show -1-(b-2)=1+(-b) by ring,Real.rpow_add hr0,Real.rpow_one]
    ring
  have htailpow (r:ℝ) (hr:1≤r) : r*r^(-b-2) ≤ r^(-3:ℝ) := by
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    calc
      r*r^(-b-2)=r^(1+(-b-2)) := by rw [Real.rpow_add hr0,Real.rpow_one]
      _≤r^(-3:ℝ) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hmass (r:ℝ) (hr:1≤r) :
      |r*Real.exp (w r)-Real.exp d*p r|≤B*r^(-3:ℝ) := by
    have hh := (logarithmic_tail_exponential_errors hr hb.le hb4 hD hK hd (ht r hr)).1
    rw [←hmodel r hr,←mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans hr)]
    have hh' := mul_le_mul_of_nonneg_left hh (zero_le_one.trans hr)
    calc
      r*|Real.exp (w r)-Real.exp d*r^(-b)| ≤ r*(B*r^(-b-2)) := hh'
      _=B*(r*r^(-b-2)) := by ring
      _≤B*r^(-3:ℝ) := mul_le_mul_of_nonneg_left (htailpow r hr) hB
  have henergy (r:ℝ) (hr:1≤r) :
      |r*(Real.exp (w r)*w r)-Real.exp d*(d*p r-b*(Real.log r*p r))|≤
        H*r^(-3:ℝ)+H*(Real.log r*r^(-3:ℝ)) := by
    have hh := (logarithmic_tail_exponential_errors hr hb.le hb4 hD hK hd (ht r hr)).2
    have hid : Real.exp d*(d*p r-b*(Real.log r*p r))=
        r*(Real.exp d*r^(-b)*(d-b*Real.log r)) := by
      have hm' := hmodel r hr
      calc
        _=(Real.exp d*p r)*(d-b*Real.log r) := by ring
        _=r*(Real.exp d*r^(-b))*(d-b*Real.log r) := by rw [hm']
        _=_ := by ring
    rw [hid,←mul_sub,abs_mul,abs_of_nonneg (zero_le_one.trans hr)]
    have hh' := mul_le_mul_of_nonneg_left hh (zero_le_one.trans hr)
    calc
      _≤r*(H*(1+Real.log r)*r^(-b-2)) := by convert! hh' using 1
      _=(H*(1+Real.log r))*(r*r^(-b-2)) := by ring
      _≤(H*(1+Real.log r))*r^(-3:ℝ) :=
        mul_le_mul_of_nonneg_left (htailpow r hr) (by positivity [Real.log_nonneg hr])
      _=_ := by ring
  have hnear (r:ℝ) (hr:r∈Ioc (0:ℝ) 1) : |r*Real.exp (w r)|≤1 := by
    have hh : Real.exp (w r)≤1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (hw r hr.1)
    rw [abs_of_nonneg (mul_nonneg hr.1.le (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_left hh hr.1.le).trans (by simpa only [mul_one] using hr.2)
  have hnearlog (r:ℝ) (hr:r∈Ioc (0:ℝ) 1) : |r*Real.log r*Real.exp (w r)|≤1 := by
    have hh : |Real.log r| ≤ 1/r := by
      rw [abs_of_nonpos (Real.log_nonpos hr.1.le hr.2),←Real.log_inv]
      have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hr.1)
      rw [one_div]
      linarith
    have hexp : Real.exp (w r)≤1 := by simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (hw r hr.1)
    rw [abs_mul,abs_mul,abs_of_pos hr.1,abs_of_pos (Real.exp_pos _)]
    have hrl : r*|Real.log r|≤1 := by
      have hh' := mul_le_mul_of_nonneg_left hh hr.1.le
      simpa only [mul_one_div_cancel hr.1.ne'] using hh'
    exact (mul_le_mul hrl hexp (Real.exp_pos _).le (by norm_num)).trans_eq (by ring)
  have hnearenergy (r:ℝ) (hr:r∈Ioc (0:ℝ) 1) : |r*(Real.exp (w r)*w r)|≤1 := by
    have hh := negative_exp_times_abs (hw r hr.1) (by norm_num : (0:ℝ)<1)
    norm_num at hh
    rw [abs_mul,abs_of_pos hr.1,abs_mul,abs_of_pos (Real.exp_pos _)]
    calc
      _=r*(|w r| * Real.exp (w r)) := by ring
      _≤r*1 := mul_le_mul_of_nonneg_left hh hr.1.le
      _≤1 := by simpa only [mul_one] using hr.2
  have hm0 := integral_error_from_logarithmic_tail (by norm_num : (0:ℝ)≤1) hB (by norm_num : (0:ℝ)≤0)
    hfi (hpowi.const_mul (Real.exp d)) hnear (fun r hr => by simpa only [zero_mul,add_zero] using hmass r hr.le)
  have hm1 := integral_error_from_logarithmic_tail (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤0) hB
    hli (hlogi.const_mul (Real.exp d)) hnearlog (fun r hr => by
      have hh := mul_le_mul_of_nonneg_left (hmass r hr.le) (Real.log_nonneg hr.le)
      have hid : r*Real.log r*Real.exp (w r)-Real.exp d*(Real.log r*p r)=
          Real.log r*(r*Real.exp (w r)-Real.exp d*p r) := by ring
      rw [hid,abs_mul,abs_of_nonneg (Real.log_nonneg hr.le)]
      convert! hh using 1
      ring)
  have he0 := integral_error_from_logarithmic_tail (by norm_num : (0:ℝ)≤1) hH hH
    hei (((hpowi.const_mul d).sub (hlogi.const_mul b)).const_mul (Real.exp d))
    hnearenergy (fun r hr => henergy r hr.le)
  simp only [integral_const_mul,hpow,hlog,zero_div,add_zero] at hm0 hm1
  have hgem : (∫r in Ioi (1:ℝ),Real.exp d*(d*p r-b*(Real.log r*p r)))=
      d*Real.exp d/(b-2)-b*Real.exp d/(b-2)^2 := by
    rw [integral_const_mul,integral_sub (hpowi.const_mul d) (hlogi.const_mul b),
      integral_const_mul,integral_const_mul]
    dsimp only [p] at *
    rw [hpow,hlog]
    dsimp only [m]
    ring
  simp only [Pi.sub_apply] at he0
  change |(∫r in Ioi (0:ℝ),r*(Real.exp (w r)*w r))-
    (∫r in Ioi (1:ℝ),Real.exp d*(d*p r-b*(Real.log r*p r)))|≤1+H/2+H/4 at he0
  rw [hgem] at he0
  constructor
  · convert! hm0.trans (show 1+B/2≤2+B+H by linarith) using 1
    dsimp [m]
    ring
  constructor
  · convert! hm1.trans (show 1+B/4≤2+B+H by linarith) using 1
    dsimp [m]
    ring
  · exact he0.trans (by linarith)

end RadialShooting.LargeRatioCorrector
