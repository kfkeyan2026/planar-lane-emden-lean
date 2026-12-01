import LinearDilationAnnulusValues
import LinearMatchedMassLimits
import LinearProjectedPotentialConvergence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open Matching ProjectionCell LinearInverse Geometric
local notation "Plane" => RadialLaplacian.Plane

def matchedDilationU (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (t ell : ℝ) (ξ x : Plane) : ℝ :=
  let a := matchedProfile p κ t hp hq
  let L := p*concentrationRate κ+ell
  let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) (Real.exp (-L)) ξ a.u
  p*(DiskRadialFamily.scalingAlpha p (κ*p)*U x+fderiv ℝ U x (x-ξ))

def matchedDilationV (p κ : ℝ) (hp : 1 < p) (hq : 1 < κ*p)
    (t ell : ℝ) (ξ x : Plane) : ℝ :=
  let a := matchedProfile p κ t hp hq
  let L := p*concentrationRate κ+ell
  let V := physicalRadialComponent (amplitudeV p (κ*p) L) p (Real.exp (-L)) ξ a.v
  p*(DiskRadialFamily.scalingBeta p (κ*p)*V x+fderiv ℝ V x (x-ξ))

/-- Fixed physical radii are kept throughout the limit. This is not an
iteration of an inner-radius limit followed by a far-field limit. -/
theorem actual_dilations_fixed_annulus_limit {k₀ k₁ m l u E κ₀ d R : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hE : 0 ≤ E) (hd : 0 < d)
    {p κ t ell : ℕ → ℝ} (hp : Tendsto p atTop atTop)
    (hκ : Tendsto κ atTop (𝓝 κ₀)) (hκI : ∀ n,κ n∈Icc k₀ k₁)
    (hκ₀ : 0 < κ₀) (ht : ∀ n,|t n| ≤ E) (hell : ∀ n,|ell n| ≤ E)
    (hp1 : ∀ n,1 < p n) (hq1 : ∀ n,1 < κ n*p n) (ξ : ℕ → Plane) :
    TendstoUniformlyOn (fun n y => matchedDilationU (p n) (κ n) (hp1 n) (hq1 n)
      (t n) (ell n) (ξ n) (ξ n+y))
      (fun _ => -(translationCoefficientU κ₀*radialA κ₀)) atTop
      {y : Plane | d ≤ ‖y‖ ∧ ‖y‖ ≤ R} ∧
    TendstoUniformlyOn (fun n y => matchedDilationV (p n) (κ n) (hp1 n) (hq1 n)
      (t n) (ell n) (ξ n) (ξ n+y))
      (fun _ => -(translationCoefficientV κ₀*radialB κ₀)) atTop
      {y : Plane | d ≤ ‖y‖ ∧ ‖y‖ ≤ R} := by
  obtain ⟨P,C,_hP,_hC,hval⟩ := actual_matched_dilations_annulus_values (R:=R) hJ hk₀ hk hm hd hE
  have hc := actual_translation_coefficients_tendsto hk₀ hk hE hp hκ hκI hell hκ₀
  have hmasses := actual_matched_masses_tendsto hJ hk₀ hk hE hp hκ hκI hκ₀ ht hp1 hq1
  let a := fun n => matchedProfile (p n) (κ n) (t n) (hp1 n) (hq1 n)
  let L := fun n => p n*concentrationRate (κ n)+ell n
  let AU := fun n => amplitudeU (p n) (κ n*p n) (L n)/κ n
  let AV := fun n => amplitudeV (p n) (κ n*p n) (L n)
  have hu : Tendsto (fun n => -(AU n*massA (a n))) atTop
      (𝓝 (-(translationCoefficientU κ₀*radialA κ₀))) := (hc.1.mul hmasses.1).neg
  have hv : Tendsto (fun n => -(AV n*massB (a n))) atTop
      (𝓝 (-(translationCoefficientV κ₀*radialB κ₀))) := (hc.2.mul hmasses.2).neg
  have hsmall : Tendsto (fun n => C/p n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hp).const_mul C
  apply uniform_pair_perturbation hsmall (hu.tendstoUniformlyOn_const _)
    (hv.tendstoUniformlyOn_const _)
  filter_upwards [hp.eventually (eventually_ge_atTop P)] with n hn y hy
  have hp0 : p n ≠ 0 := (zero_lt_one.trans (hp1 n)).ne'
  have hk0 : κ n ≠ 0 := (hk₀.trans_le (hκI n).1).ne'
  have hAU : p n*(amplitudeU (p n) (κ n*p n) (L n)/(κ n*p n))=AU n := by
    dsimp [AU]
    field_simp
  have hAV : p n*(amplitudeV (p n) (κ n*p n) (L n)/p n)=AV n := by
    dsimp [AV]
    field_simp
  have hh := (hval (p n) (κ n) hn (hκI n)).2.2 (hp1 n) (hq1 n) (t n) (ell n)
    (ht n) (hell n) (ξ n) (ξ n+y) (by simpa using hy.1) (by simpa using hy.2)
  change |matchedDilationU (p n) (κ n) (hp1 n) (hq1 n) (t n) (ell n) (ξ n) (ξ n+y)+
      p n*(amplitudeU (p n) (κ n*p n) (L n)/(κ n*p n))*massA (a n)|+
    |matchedDilationV (p n) (κ n) (hp1 n) (hq1 n) (t n) (ell n) (ξ n) (ξ n+y)+
      p n*(amplitudeV (p n) (κ n*p n) (L n)/p n)*massB (a n)| ≤ C/p n at hh
  rw [hAU,hAV] at hh
  simpa only [sub_neg_eq_add] using hh

end RadialPower.ProjectedLinear
