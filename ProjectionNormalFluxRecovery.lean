import ProjectionWeakC1Multiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem real_mul_integrable_L2 {Ω : Set E} {f g : E → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω)) :
    Integrable (fun x => f x*g x) (volume.restrict Ω) := by
  convert! hf.integrable_mul hg using 1

theorem weakPartial_add_L2 {Ω : Set E} {i : Fin d} {f₁ f₂ g₁ g₂ : E → ℝ}
    (h₁ : DeGiorgi.HasWeakPartialDeriv i g₁ f₁ Ω)
    (h₂ : DeGiorgi.HasWeakPartialDeriv i g₂ f₂ Ω)
    (hf₁ : MemLp f₁ 2 (volume.restrict Ω)) (hf₂ : MemLp f₂ 2 (volume.restrict Ω))
    (hg₁ : MemLp g₁ 2 (volume.restrict Ω)) (hg₂ : MemLp g₂ 2 (volume.restrict Ω)) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => g₁ x+g₂ x) (fun x => f₁ x+f₂ x) Ω := by
  intro φ hφ hc hs
  have hφLp : MemLp φ 2 (volume.restrict Ω) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω
  have hDφLp : MemLp (fun x => (fderiv ℝ φ x) (EuclideanSpace.single i 1)) 2
      (volume.restrict Ω) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  simp_rw [add_mul]
  rw [integral_add (real_mul_integrable_L2 hf₁ hDφLp) (real_mul_integrable_L2 hf₂ hDφLp),
    integral_add (real_mul_integrable_L2 hg₁ hφLp) (real_mul_integrable_L2 hg₂ hφLp),
    h₁ φ hφ hc hs,h₂ φ hφ hc hs]
  ring

theorem weakPartial_neg {Ω : Set E} {i : Fin d} {f g : E → ℝ}
    (h : DeGiorgi.HasWeakPartialDeriv i g f Ω) :
    DeGiorgi.HasWeakPartialDeriv i (fun x => -g x) (fun x => -f x) Ω := by
  intro φ hφ hc hs
  simp_rw [neg_mul,integral_neg]
  rw [h φ hφ hc hs]

theorem bounded_continuous_multiplier_memLp {Ω : Set E} {a f : E → ℝ}
    (ha : Continuous a) {K : ℝ} (hK : ∀ x, |a x| ≤ K)
    (hf : MemLp f 2 (volume.restrict Ω)) :
    MemLp (fun x => a x*f x) 2 (volume.restrict Ω) := by
  apply hf.of_le_mul (c := K) (ha.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact .of_forall fun x => by
    simpa only [Pi.mul_apply,norm_mul,Real.norm_eq_abs] using
      mul_le_mul_of_nonneg_right (hK x) (abs_nonneg (f x))

/-- The scalar divergence equation determines the true weak normal
derivative of its normal flux once the tangential flux derivative is known.
Every integral split is justified by actual L2 membership. -/
theorem normal_flux_weak_derivative
    {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {f₀ f₁ q g : (EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) (hf₁ : MemLp f₁ 2 (volume.restrict Ω))
    (hq : MemLp q 2 (volume.restrict Ω)) (hg : MemLp g 2 (volume.restrict Ω))
    (hqx : DeGiorgi.HasWeakPartialDeriv 0 q f₀ Ω)
    (heq : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, f₀ x*(fderiv ℝ φ x) (EuclideanSpace.single 0 1) +
        f₁ x*(fderiv ℝ φ x) (EuclideanSpace.single 1 1)) = ∫ x in Ω, g x*φ x) :
    DeGiorgi.HasWeakPartialDeriv 1 (fun x => -g x-q x) f₁ Ω := by
  intro φ hφ hc hs
  have hφLp : MemLp φ 2 (volume.restrict Ω) :=
    (hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω
  have hDφLp (j : Fin 2) : MemLp (fun x => (fderiv ℝ φ x) (EuclideanSpace.single j 1))
      2 (volume.restrict Ω) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  have he := heq φ hφ hc hs
  rw [integral_add (real_mul_integrable_L2 hf₀ (hDφLp 0)) (real_mul_integrable_L2 hf₁ (hDφLp 1)),
    hqx φ hφ hc hs] at he
  simp_rw [sub_mul,neg_mul]
  have hn : Integrable (fun x => -(g x*φ x)) (volume.restrict Ω) := by
    convert! (real_mul_integrable_L2 hg hφLp).neg using 1
  rw [integral_sub hn (real_mul_integrable_L2 hq hφLp),integral_neg]
  linarith

end RadialPower.ProjectionBoundaryRegularity
