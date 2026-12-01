import LinearMatchedTailConstants
import LinearActualCoefficientLimits

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.ProjectedLinear
open Matching ProjectionCell LinearInverse Geometric

theorem canonical_masses_closed_form {κ : ℝ} (hκ : 0 < κ) :
    radialA κ=2*(1+κ) ∧ radialB κ=2*(1+1/κ) :=
  massRatioParameter_masses globalSolution hκ

theorem actual_matched_masses_uniform_error {k₀ k₁ m l u E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hE : 0 ≤ E) :
    ∃ P D : ℝ,0 < P ∧ 0 < D ∧ ∀ p κ t : ℝ,P ≤ p → κ∈Icc k₀ k₁ → |t| ≤ E →
      ∀ hp : 1 < p,∀ hq : 1 < κ*p,
      |massA (matchedProfile p κ t hp hq)-radialA κ|+
        |massB (matchedProfile p κ t hp hq)-radialB κ| ≤ D/p := by
  obtain ⟨P,D,hP,hD,hcoef⟩ := Matching.ExpansionParameterInterval.uniform_shifted_coefficient_smallness hJ hk₀ hk hE
  refine ⟨P,2*D,hP,by positivity,?_⟩
  intro p κ t hpP hκ ht hp hq
  have hs := hcoef p κ t hpP hκ ht
  have he : ‖shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)‖ ≤ D/p :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hs.2.2.2.1
  have H := (norm_fst_le (shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ))).trans he
  have HA := (norm_fst_le (shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).1).trans H
  have HB := (norm_snd_le (shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).1).trans H
  have ha : |massA (matchedProfile p κ t hp hq)-radialA κ| ≤ D/p := by
    simpa only [matchedProfile,Prod.fst_sub,shiftedCoefficient_eq_actual p κ t hp hq,
      entire_coefficient_mass_pair,radialA,Real.norm_eq_abs] using HA
  have hb : |massB (matchedProfile p κ t hp hq)-radialB κ| ≤ D/p := by
    simpa only [matchedProfile,Prod.fst_sub,Prod.snd_sub,shiftedCoefficient_eq_actual p κ t hp hq,
      entire_coefficient_mass_pair,radialB,Real.norm_eq_abs] using HB
  calc
    _ ≤ D/p+D/p := add_le_add ha hb
    _ = _ := by ring

theorem actual_matched_masses_tendsto {k₀ k₁ m l u E κ₀ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hE : 0 ≤ E) {p κ t : ℕ → ℝ}
    (hp : Tendsto p atTop atTop) (hκ : Tendsto κ atTop (𝓝 κ₀))
    (hκI : ∀ n,κ n∈Icc k₀ k₁) (hκ₀ : 0 < κ₀) (ht : ∀ n,|t n| ≤ E)
    (hp1 : ∀ n,1 < p n) (hq1 : ∀ n,1 < κ n*p n) :
    Tendsto (fun n => massA (matchedProfile (p n) (κ n) (t n) (hp1 n) (hq1 n))) atTop (𝓝 (radialA κ₀)) ∧
    Tendsto (fun n => massB (matchedProfile (p n) (κ n) (t n) (hp1 n) (hq1 n))) atTop (𝓝 (radialB κ₀)) := by
  obtain ⟨P,D,_hP,_hD,herr⟩ := actual_matched_masses_uniform_error hJ hk₀ hk hE
  let a := fun n => matchedProfile (p n) (κ n) (t n) (hp1 n) (hq1 n)
  have hDlim : Tendsto (fun n => D/p n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hp).const_mul D
  have he : ∀ᶠ n in atTop, |massA (a n)-radialA (κ n)|+|massB (a n)-radialB (κ n)| ≤ D/p n := by
    filter_upwards [hp.eventually (eventually_ge_atTop P)] with n hn
    exact herr (p n) (κ n) (t n) hn (hκI n) (ht n) (hp1 n) (hq1 n)
  have hpair : Tendsto (fun n => |massA (a n)-radialA (κ n)|+|massB (a n)-radialB (κ n)|) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))) he hDlim
  have ha : Tendsto (fun n => massA (a n)-radialA (κ n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using squeeze_zero (fun _ => abs_nonneg _)
      (fun _ => le_add_of_nonneg_right (abs_nonneg _)) hpair
  have hb : Tendsto (fun n => massB (a n)-radialB (κ n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using squeeze_zero (fun _ => abs_nonneg _)
      (fun _ => le_add_of_nonneg_left (abs_nonneg _)) hpair
  have hA : Tendsto (fun n => radialA (κ n)) atTop (𝓝 (radialA κ₀)) := by
    simp_rw [(canonical_masses_closed_form (hk₀.trans_le (hκI _).1)).1,
      (canonical_masses_closed_form hκ₀).1]
    exact (tendsto_const_nhds.add hκ).const_mul 2
  have hB : Tendsto (fun n => radialB (κ n)) atTop (𝓝 (radialB κ₀)) := by
    simp_rw [(canonical_masses_closed_form (hk₀.trans_le (hκI _).1)).2,
      (canonical_masses_closed_form hκ₀).2]
    exact (tendsto_const_nhds.add (tendsto_const_nhds.div hκ hκ₀.ne')).const_mul 2
  constructor
  · simpa only [sub_add_cancel,zero_add] using ha.add hA
  · simpa only [sub_add_cancel,zero_add] using hb.add hB

end RadialPower.ProjectedLinear
