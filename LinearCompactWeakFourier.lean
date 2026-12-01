import Mathlib

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section

open MeasureTheory Set Filter
open scoped FourierTransform InnerProductSpace Topology ContDiff RealInnerProductSpace

namespace RadialPower.ProjectedLinear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem compact_weak_directional_fourier
    {f g : V → ℝ}
    (hf : Integrable f (volume : Measure V))
    (hg : Integrable g (volume : Measure V))
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (m ξ : V)
    (hw : ∀ φ : V → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ x : V, f x * (fderiv ℝ φ x) m) =
        -(∫ x : V, g x * φ x)) :
    𝓕 (fun x : V => (g x : ℂ)) ξ =
      (2 * Real.pi * Complex.I * (inner ℝ m ξ : ℂ)) *
        𝓕 (fun x : V => (f x : ℂ)) ξ := by
  classical
  let K : Set V := tsupport f ∪ tsupport g
  have hK : IsCompact K := hfc.union hgc
  obtain ⟨R, hR⟩ := (hK.image continuous_norm).bddAbove
  let b : ContDiffBump (0 : V) :=
    { rIn := max R 0 + 1
      rOut := max R 0 + 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  have hKb : ∀ x ∈ K, x ∈ Metric.ball (0 : V) b.rIn := by
    intro x hx
    have hxR : ‖x‖ ≤ R := hR ⟨x, hx, rfl⟩
    simp only [Metric.mem_ball, dist_zero_right]
    change ‖x‖ < max R 0 + 1
    have : R ≤ max R 0 := le_max_left _ _
    linarith
  let e : V → ℂ := fun x => (Real.fourierChar (-inner ℝ x ξ) : ℂ)
  let A : ℂ := 2 * Real.pi * Complex.I * (inner ℝ m ξ : ℂ)
  let ψ : V → ℂ := fun x => (b x : ℂ) * e x
  have he : ContDiff ℝ (⊤ : ℕ∞) e := by
    have hi : ContDiff ℝ (⊤ : ℕ∞) (fun x : V => inner ℝ x ξ) := by
      have hi0 := (innerSL ℝ ξ).contDiff (n := (⊤ : ℕ∞))
      simpa only [innerSL_apply_apply, real_inner_comm] using! hi0
    have hr : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : V => 2 * Real.pi * -inner ℝ x ξ) :=
      contDiff_const.mul hi.neg
    have hc : ContDiff ℝ (⊤ : ℕ∞)
        (fun x : V => ((2 * Real.pi * -inner ℝ x ξ : ℝ) : ℂ)) := by
      simpa only [Function.comp_def] using!
        Complex.ofRealCLM.contDiff.comp hr
    simpa [e, Real.fourierChar_apply] using!
      Complex.contDiff_exp.comp (hc.mul contDiff_const)
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    dsimp [ψ]
    exact (Complex.ofRealCLM.contDiff.comp b.contDiff).mul he
  have hψcompact : HasCompactSupport ψ := by
    apply b.hasCompactSupport.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    change (b x : ℂ) * e x ≠ 0 at hx
    change b x ≠ 0
    intro hb
    exact hx (by simp [hb])
  have hψre : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ψ x).re) :=
    Complex.reCLM.contDiff.comp hψ
  have hψim : ContDiff ℝ (⊤ : ℕ∞) (fun x => (ψ x).im) :=
    Complex.imCLM.contDiff.comp hψ
  have hψrecompact : HasCompactSupport (fun x => (ψ x).re) := by
    apply hψcompact.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    change (ψ x).re ≠ 0 at hx
    change ψ x ≠ 0
    intro h
    exact hx (by simp [h])
  have hψimcompact : HasCompactSupport (fun x => (ψ x).im) := by
    apply hψcompact.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro x hx
    change (ψ x).im ≠ 0 at hx
    change ψ x ≠ 0
    intro h
    exact hx (by simp [h])
  have heder (x : V) :
      (fderiv ℝ e x) m = -A * e x := by
    change
      (fderiv ℝ
        (fun v : V => (Real.fourierChar (-((innerSL ℝ) v ξ)) : ℂ)) x) m =
      -(2 * Real.pi * Complex.I * (inner ℝ m ξ : ℂ)) *
        (Real.fourierChar (-inner ℝ x ξ) : ℂ)
    rw [Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ)]
    change
      -2 * Real.pi * Complex.I * (inner ℝ m ξ : ℂ) *
          (Real.fourierChar (-inner ℝ x ξ) : ℂ) =
        -(2 * Real.pi * Complex.I * (inner ℝ m ξ : ℂ)) *
          (Real.fourierChar (-inner ℝ x ξ) : ℂ)
    ring
  have hlocal (x : V) (hx : x ∈ K) : ψ =ᶠ[𝓝 x] e := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball (hKb x hx)] with y hy
    simp [ψ, hy]
  have hF (x : V) :
      (f x : ℂ) * (fderiv ℝ ψ x) m =
        -A * (e x * (f x : ℂ)) := by
    by_cases hx : f x = 0
    · simp [hx]
    · have hxK : x ∈ K :=
        Or.inl (subset_closure (show x ∈ Function.support f from hx))
      rw [(hlocal x hxK).fderiv_eq, heder]
      ring
  have hG (x : V) :
      (g x : ℂ) * ψ x = e x * (g x : ℂ) := by
    by_cases hx : g x = 0
    · simp [hx]
    · have hxK : x ∈ K :=
        Or.inr (subset_closure (show x ∈ Function.support g from hx))
      have hb : b x = 1 :=
        b.one_of_mem_closedBall (Metric.ball_subset_closedBall (hKb x hxK))
      simp [ψ, hb, mul_comm]
  have heF : Integrable (fun x => e x * (f x : ℂ)) (volume : Measure V) := by
    simpa only [e, Circle.smul_def, smul_eq_mul] using!
      (Real.fourierIntegral_convergent_iff ξ).2 hf.ofReal
  have heG : Integrable (fun x => e x * (g x : ℂ)) (volume : Measure V) := by
    simpa only [e, Circle.smul_def, smul_eq_mul] using!
      (Real.fourierIntegral_convergent_iff ξ).2 hg.ofReal
  have hFi : Integrable
      (fun x => (f x : ℂ) * (fderiv ℝ ψ x) m) (volume : Measure V) := by
    exact (heF.const_mul (-A)).congr (Filter.Eventually.of_forall fun x => (hF x).symm)
  have hGi : Integrable
      (fun x => (g x : ℂ) * ψ x) (volume : Measure V) := by
    exact heG.congr (Filter.Eventually.of_forall fun x => (hG x).symm)
  have hreder (x : V) :
      (fderiv ℝ (fun y => (ψ y).re) x) m =
        ((fderiv ℝ ψ x) m).re := by
    have hd := (hψ.differentiable (by simp) x).hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply] using!
      congrArg (fun L : V →L[ℝ] ℝ => L m)
        (Complex.reCLM.hasFDerivAt.comp x hd).fderiv
  have himder (x : V) :
      (fderiv ℝ (fun y => (ψ y).im) x) m =
        ((fderiv ℝ ψ x) m).im := by
    have hd := (hψ.differentiable (by simp) x).hasFDerivAt
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      Complex.imCLM_apply] using!
      congrArg (fun L : V →L[ℝ] ℝ => L m)
        (Complex.imCLM.hasFDerivAt.comp x hd).fderiv
  have hweak :
      (∫ x : V, (f x : ℂ) * (fderiv ℝ ψ x) m) =
        -(∫ x : V, (g x : ℂ) * ψ x) := by
    apply Complex.ext
    · have h := hw (fun x => (ψ x).re) hψre hψrecompact
      change
        Complex.reCLM (∫ x : V, (f x : ℂ) * (fderiv ℝ ψ x) m) =
          -Complex.reCLM (∫ x : V, (g x : ℂ) * ψ x)
      rw [← Complex.reCLM.integral_comp_comm hFi,
        ← Complex.reCLM.integral_comp_comm hGi]
      simpa only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hreder] using h
    · have h := hw (fun x => (ψ x).im) hψim hψimcompact
      change
        Complex.imCLM (∫ x : V, (f x : ℂ) * (fderiv ℝ ψ x) m) =
          -Complex.imCLM (∫ x : V, (g x : ℂ) * ψ x)
      rw [← Complex.imCLM.integral_comp_comm hFi,
        ← Complex.imCLM.integral_comp_comm hGi]
      simpa only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, himder] using h
  have hfourier (u : V → ℝ) :
      𝓕 (fun x => (u x : ℂ)) ξ = ∫ x : V, e x * (u x : ℂ) := by
    simp only [Real.fourier_eq, e, Circle.smul_def, smul_eq_mul]
  rw [hfourier g, hfourier f]
  change (∫ x : V, e x * (g x : ℂ)) =
    A * (∫ x : V, e x * (f x : ℂ))
  have hFint :
      (∫ x : V, (f x : ℂ) * (fderiv ℝ ψ x) m) =
        -A * (∫ x : V, e x * (f x : ℂ)) := by
    simp_rw [hF]
    exact integral_const_mul _ _
  have hGint :
      (∫ x : V, (g x : ℂ) * ψ x) =
        ∫ x : V, e x * (g x : ℂ) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall hG
  rw [hFint, hGint, neg_mul] at hweak
  exact (neg_injective hweak).symm

end RadialPower.ProjectedLinear
