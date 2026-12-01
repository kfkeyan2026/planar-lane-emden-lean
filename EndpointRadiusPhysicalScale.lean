import EndpointRadiusTailApprox
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
namespace RadialShooting.EndpointRadius
open RadialPower.ProjectionCell

def physicalScale (p κ ell : ℝ) : ℝ := Real.exp (-(p*concentrationRate κ+ell))

theorem physical_scale_pos (p κ ell : ℝ) : 0 < physicalScale p κ ell := Real.exp_pos _

theorem physical_cutoff_tendsto (p κ ell : ℕ → ℝ)
    (hδ : Tendsto (fun n => physicalScale (p n) (κ n) (ell n)) atTop (𝓝 0))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => R/physicalScale (p n) (κ n) (ell n)) atTop atTop := by
  have hright : Tendsto (fun n => physicalScale (p n) (κ n) (ell n)) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ,Eventually.of_forall fun n => physical_scale_pos _ _ _⟩
  have hi := (tendsto_inv_nhdsGT_zero.comp hright).const_mul_atTop hR
  simpa only [Function.comp_def,div_eq_mul_inv] using hi

theorem physical_tail_coordinate {p κ ell R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    tailCoordinate κ (R/physicalScale p κ ell)=p/(1+κ)+(2*ell+2*Real.log R)/κ := by
  unfold tailCoordinate physicalScale concentrationRate
  rw [Real.log_div hR.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hk : 1+κ ≠ 0 := by positivity
  field_simp
  ring

theorem ratio_factor_tendsto (κ : ℕ → ℝ) (hκ : Tendsto κ atTop atTop) :
    Tendsto (fun n => κ n/(1+κ n)) atTop (𝓝 (1:ℝ)) := by
  have hi : Tendsto (fun n => 1/(1+κ n)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop 1 hκ)
  have ht : Tendsto (fun n => 1-1/(1+κ n)) atTop (𝓝 (1:ℝ)) := by
    simpa only [sub_zero] using hi.const_sub 1
  apply ht.congr'
  filter_upwards [hκ.eventually_gt_atTop 0] with n hn
  field_simp
  ring

theorem physical_coordinate_finite (p κ ell : ℕ → ℝ)
    (hκ : Tendsto κ atTop atTop) {L ellStar R : ℝ}
    (hL : Tendsto (fun n => p n/κ n) atTop (𝓝 L))
    (hell : Tendsto (fun n => ell n/κ n) atTop (𝓝 ellStar)) (hR : 0 < R) :
    Tendsto (fun n => tailCoordinate (κ n) (R/physicalScale (p n) (κ n) (ell n)))
      atTop (𝓝 (L+2*ellStar)) := by
  have hc : Tendsto (fun n => (2*Real.log R)/κ n) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop hκ
  have ht := ((hL.mul (ratio_factor_tendsto κ hκ)).add (hell.const_mul 2)).add hc
  simp only [mul_one,add_zero] at ht
  apply ht.congr'
  filter_upwards [hκ.eventually_gt_atTop 0] with n hn
  rw [physical_tail_coordinate hn hR]
  field_simp
  ring

theorem normalized_correction_bound (κ ell : ℕ → ℝ) (hκ : Tendsto κ atTop atTop)
    (hell : ell =O[atTop] κ) :
    ∃C : ℝ,0 < C ∧ ∀ᶠn in atTop,|ell n/κ n| ≤ C := by
  obtain ⟨C,hC,hb⟩ := Asymptotics.isBigO_iff'.mp hell
  refine ⟨C,hC,?_⟩
  filter_upwards [hκ.eventually_gt_atTop 0,hb] with n hn hbn
  rw [abs_div,abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  simpa only [Real.norm_eq_abs,abs_of_pos hn] using hbn

theorem physical_coordinate_comparison (p κ ell : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop atTop)
    (hell : ell =O[atTop] κ) {R : ℝ} (hR : 0 < R) :
    ∃B : ℝ,0 < B ∧ ∀ᶠn in atTop,
      (p n/κ n)/2-B ≤ tailCoordinate (κ n) (R/physicalScale (p n) (κ n) (ell n)) ∧
      tailCoordinate (κ n) (R/physicalScale (p n) (κ n) (ell n)) ≤ p n/κ n+B := by
  obtain ⟨C,hC,hb⟩ := normalized_correction_bound κ ell hκ hell
  let B := 2*C+2*|Real.log R|+1
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  filter_upwards [hp.eventually_gt_atTop 0,hκ.eventually_ge_atTop 1,hb] with n hpn hκn hbn
  have hk : 0 < κ n := zero_lt_one.trans_le hκn
  have hk1 : 0 < 1+κ n := by positivity
  have hmainup : p n/(1+κ n) ≤ p n/κ n := div_le_div_of_nonneg_left hpn.le hk (by linarith)
  have hmainlo : (p n/κ n)/2 ≤ p n/(1+κ n) := by
    have hh := div_le_div_of_nonneg_left hpn.le hk1 (show 1+κ n ≤ 2*κ n by linarith)
    convert! hh using 1
    ring
  have hlog : |(2*Real.log R)/κ n| ≤ 2*|Real.log R| := by
    rw [abs_div,abs_of_pos hk,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_self (by positivity) hκn
  have hc : |(2*ell n+2*Real.log R)/κ n| ≤ 2*C+2*|Real.log R| := by
    rw [add_div,show 2*ell n/κ n=2*(ell n/κ n) by ring]
    have he : |2*(ell n/κ n)| ≤ 2*C := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left hbn (by norm_num)
    exact (abs_add_le _ _).trans (add_le_add he hlog)
  rw [physical_tail_coordinate hk hR]
  have hc' := abs_le.mp hc
  dsimp only [B]
  constructor <;> linarith

theorem physical_coordinate_infinite_iff (p κ ell : ℕ → ℝ)
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop atTop)
    (hell : ell =O[atTop] κ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => tailCoordinate (κ n) (R/physicalScale (p n) (κ n) (ell n))) atTop atTop ↔
      Tendsto (fun n => p n/κ n) atTop atTop := by
  obtain ⟨B,_hB,hb⟩ := physical_coordinate_comparison p κ ell hp hκ hell hR
  constructor
  · intro ht
    have hs : Tendsto (fun n => tailCoordinate (κ n) (R/physicalScale (p n) (κ n) (ell n))-B) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-B) ht
    exact tendsto_atTop_mono' atTop (hb.mono fun n hn => by linarith [hn.2]) hs
  · intro ht
    have hs : Tendsto (fun n => (p n/κ n)/2-B) atTop atTop := by
      exact tendsto_atTop_add_const_right atTop (-B) (ht.atTop_div_const (by norm_num))
    exact tendsto_atTop_mono' atTop (hb.mono fun _ hn => hn.1) hs

end RadialShooting.EndpointRadius
