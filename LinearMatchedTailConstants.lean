import MatchingResidualIdentity
import GeometricMatchedIdentity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set RadialShooting
namespace RadialPower.ProjectedLinear
open Matching ProjectionCell Geometric

theorem canonical_mass_scale_balances {κ : ℝ} (hκ : 0 < κ) :
    radialA κ*concentrationRate κ=κ ∧ radialB κ*concentrationRate κ=1 := by
  obtain ⟨ha,hb⟩ := massRatioParameter_masses globalSolution hκ
  change radialA κ=2*(1+κ) at ha
  change radialB κ=2*(1+1/κ) at hb
  rw [ha,hb]
  dsimp [concentrationRate]
  constructor
  · field_simp
  · field_simp
    ring

/-- Cancellation of the true large physical constant follows from the actual
finite mass expansion; no matching equation or cancellation premise is used. -/
theorem uniform_matched_physical_tail_constants {k₀ k₁ m l u E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hE : 0 ≤ E) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ →
      1 < p ∧ 1 < κ*p ∧ ∀ hp : 1 < p,∀ hq : 1 < κ*p,∀ t ell : ℝ,
      |t| ≤ E → |ell| ≤ E →
      let a := matchedProfile p κ t hp hq
      let L := p*concentrationRate κ+ell
      |κ*p+tailC a-massA a*L|+|p+tailD a-massB a*L| ≤ C := by
  obtain ⟨P,D,hP,hD,hcoef⟩ := Matching.ExpansionParameterInterval.uniform_shifted_coefficient_smallness hJ hk₀ hk hE
  refine ⟨P,2*D*(E+2),hP,by positivity,?_⟩
  intro p κ hpP hκ
  have hκ0 := hk₀.trans_le hκ.1
  have hzero := hcoef p κ 0 hpP hκ (by simpa using hE)
  refine ⟨hzero.1,hzero.2.1,?_⟩
  intro hp hq t ell ht hell
  have hs := hcoef p κ t hpP hκ ht
  have he : ‖shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)‖ ≤ D/p :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hs.2.2.2.1
  have hv : ‖shiftedCoefficient p κ t‖ ≤ D :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hs.2.2.2.2
  let a := matchedProfile p κ t hp hq
  have ha : |massA a-radialA κ| ≤ D/p := by
    have H := (norm_fst_le (shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ))).trans he
    have H' := (norm_fst_le (shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).1).trans H
    simpa only [a,matchedProfile,Prod.fst_sub,shiftedCoefficient_eq_actual p κ t hp hq,entire_coefficient_mass_pair,
      radialA,Real.norm_eq_abs] using H'
  have hb : |massB a-radialB κ| ≤ D/p := by
    have H := (norm_fst_le (shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ))).trans he
    have H' := (norm_snd_le (shiftedCoefficient p κ t-entireCoefficientMap globalSolution (massRatioParameter globalSolution κ)).1).trans H
    simpa only [a,matchedProfile,Prod.fst_sub,Prod.snd_sub,shiftedCoefficient_eq_actual p κ t hp hq,entire_coefficient_mass_pair,
      radialB,Real.norm_eq_abs] using H'
  have hmass : |massA a| ≤ D ∧ |massB a| ≤ D := by
    have H := (norm_fst_le (shiftedCoefficient p κ t)).trans hv
    exact ⟨by simpa only [a,matchedProfile,shiftedCoefficient_eq_actual p κ t hp hq,Real.norm_eq_abs] using
      (norm_fst_le (shiftedCoefficient p κ t).1).trans H,
      by simpa only [a,matchedProfile,shiftedCoefficient_eq_actual p κ t hp hq,Real.norm_eq_abs] using
      (norm_snd_le (shiftedCoefficient p κ t).1).trans H⟩
  have htail : |tailC a| ≤ D ∧ |tailD a| ≤ D := by
    have H := (norm_snd_le (shiftedCoefficient p κ t)).trans hv
    exact ⟨by simpa only [a,matchedProfile,shiftedCoefficient_eq_actual p κ t hp hq,Real.norm_eq_abs] using
      (norm_fst_le (shiftedCoefficient p κ t).2).trans H,
      by simpa only [a,matchedProfile,shiftedCoefficient_eq_actual p κ t hp hq,Real.norm_eq_abs] using
      (norm_snd_le (shiftedCoefficient p κ t).2).trans H⟩
  have hp0 : 0 < p := by linarith
  have hlam0 : 0 ≤ concentrationRate κ := by dsimp [concentrationRate]; positivity
  have hlam1 : concentrationRate κ ≤ 1 := (concentrationRate_compact_bounds hk₀ hκ).2.2.trans (by norm_num)
  obtain ⟨hbalA,hbalB⟩ := canonical_mass_scale_balances hκ0
  have scalar (b b₀ c q : ℝ) (hbb : |b-b₀| ≤ D/p) (hbD : |b| ≤ D)
      (hcD : |c| ≤ D) (hbal : b₀*concentrationRate κ=q) :
      |q*p+c-b*(p*concentrationRate κ+ell)| ≤ D*(E+2) := by
    have hid : q*p+c-b*(p*concentrationRate κ+ell) =
        -(b-b₀)*(p*concentrationRate κ)+c-b*ell := by rw [←hbal]; ring
    rw [hid]
    have hfirst : |-(b-b₀)*(p*concentrationRate κ)| ≤ D := by
      rw [abs_mul,abs_neg,abs_of_nonneg (mul_nonneg hp0.le hlam0)]
      calc
        _ ≤ (D/p)*(p*concentrationRate κ) := mul_le_mul_of_nonneg_right hbb (mul_nonneg hp0.le hlam0)
        _ = D*concentrationRate κ := by field_simp
        _ ≤ D := by nlinarith
    have hlast : |b*ell| ≤ D*E := by rw [abs_mul]; exact mul_le_mul hbD hell (abs_nonneg _) hD.le
    calc
      _ ≤ |-(b-b₀)*(p*concentrationRate κ)|+|c|+|b*ell| :=
        (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ D*(E+2) := by nlinarith
  dsimp only
  have hU := scalar (massA a) (radialA κ) (tailC a) κ ha hmass.1 htail.1 hbalA
  have hV := scalar (massB a) (radialB κ) (tailD a) 1 hb hmass.2 htail.2 hbalB
  simp only [one_mul] at hV
  linarith

end RadialPower.ProjectedLinear
