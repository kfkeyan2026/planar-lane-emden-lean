import MatchingAmplitudeRatios
import MatchingC1Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.Matching
open ProjectionCell C1Algebra
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem exp_ratio_joint_C1 {f g : X → ℝ} {x : X} {c E C p : ℝ}
    (hf : ContDiffAt ℝ 1 f x) (hg : ContDiffAt ℝ 1 g x)
    (hfd : ‖fderiv ℝ f x‖≤1) (hgd : ‖fderiv ℝ g x‖≤1)
    (hc : 0≤c) (hC : 0≤C) (hp : 0<p) (hb : c≤C/p) (hlarge : 2*C*E≤p)
    (hfE : |f x|≤E) (hgE : |g x|≤E) :
    ContDiffAt ℝ 1 (fun y => Real.exp (c*(g y-f y))-1) x ∧
    BoundAt (fun y => Real.exp (c*(g y-f y))-1) x ((4*C*E+2*Real.exp 1*C)/p) := by
  have hE : 0≤E := (abs_nonneg _).trans hfE
  have hval := exp_ratio_small hc hC hp hb hlarge hfE hgE
  have hs : ContDiffAt ℝ 1 (fun y => Real.exp (c*(g y-f y))-1) x :=
    (contDiffAt_const.mul (hg.sub hf)).exp.sub contDiffAt_const
  have hd : HasFDerivAt (fun y => Real.exp (c*(g y-f y))-1)
      ((Real.exp (c*(g x-f x))*c) • (fderiv ℝ g x-fderiv ℝ f x)) x := by
    have hh := ((((hg.differentiableAt (by norm_num)).hasFDerivAt.sub
      (hf.differentiableAt (by norm_num)).hasFDerivAt).const_mul c).exp).sub_const 1
    simpa only [smul_smul,Pi.sub_apply] using hh
  have hdif : ‖fderiv ℝ g x-fderiv ℝ f x‖≤2 :=
    (norm_sub_le _ _).trans (by linarith)
  have hder : ‖fderiv ℝ (fun y => Real.exp (c*(g y-f y))-1) x‖≤2*Real.exp 1*C/p := by
    rw [hd.fderiv,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ (Real.exp 1*C/p)*2 := mul_le_mul hval.2 hdif (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨hs,hd.differentiableAt,?_,?_⟩
  · exact hval.1.trans (by rw [add_div]; exact le_add_of_nonneg_right (by positivity))
  · exact hder.trans (by rw [add_div]; exact le_add_of_nonneg_left (by positivity))

/-- Actual full Frechet derivative control after any two scalar offset maps
with derivative norm at most one; in particular this applies to coordinate
projections on the entire configuration/state product. -/
theorem actual_amplitude_ratios_joint_C1 {k₀ k₁ E : ℝ}
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hE : 0≤E) :
    ∃ P D : ℝ,0<P ∧ 0<D ∧ ∀ p κ L : ℝ, P≤p → κ∈Icc k₀ k₁ →
      ∀ (f g : X → ℝ) (x : X),
      ContDiffAt ℝ 1 f x → ContDiffAt ℝ 1 g x →
      ‖fderiv ℝ f x‖≤1 → ‖fderiv ℝ g x‖≤1 → |f x|≤E → |g x|≤E →
      let AU := fun y => amplitudeU p (κ*p) (L+g y)/amplitudeU p (κ*p) (L+f y)-1
      let AV := fun y => amplitudeV p (κ*p) (L+g y)/amplitudeV p (κ*p) (L+f y)-1
      ContDiffAt ℝ 1 AU x ∧ BoundAt AU x (D/p) ∧
      ContDiffAt ℝ 1 AV x ∧ BoundAt AV x (D/p) := by
  obtain ⟨P,C,hP,hC,hbound⟩ := scaling_exponents_uniform hk₀ hk
  let D := 4*C*E+2*Real.exp 1*C
  refine ⟨max P (2*C*E),D,hP.trans_le (le_max_left _ _),by dsimp [D]; positivity,?_⟩
  intro p κ L hp hκ f g x hf hg hfd hgd hfE hgE
  have hpP : P≤p := (le_max_left _ _).trans hp
  have hp0 : 0<p := hP.trans_le hpP
  obtain ⟨hU,hV,hbU,hbV⟩ := hbound p κ hpP hκ
  have hlarge : 2*C*E≤p := (le_max_right _ _).trans hp
  have hu := exp_ratio_joint_C1 hf hg hfd hgd hU.le hC.le hp0 hbU hlarge hfE hgE
  have hv := exp_ratio_joint_C1 hf hg hfd hgd hV.le hC.le hp0 hbV hlarge hfE hgE
  have heU : (fun y => amplitudeU p (κ*p) (L+g y)/amplitudeU p (κ*p) (L+f y)-1)=
      (fun y => Real.exp (exponentU p (κ*p)*(g y-f y))-1) := by
    funext y
    rw [(actual_amplitude_ratios p (κ*p) L (f y) (g y)).1]
  have heV : (fun y => amplitudeV p (κ*p) (L+g y)/amplitudeV p (κ*p) (L+f y)-1)=
      (fun y => Real.exp (exponentV p (κ*p)*(g y-f y))-1) := by
    funext y
    rw [(actual_amplitude_ratios p (κ*p) L (f y) (g y)).2]
  dsimp only
  rw [heU,heV]
  exact ⟨hu.1,hu.2,hv.1,hv.2⟩

end RadialPower.Matching
