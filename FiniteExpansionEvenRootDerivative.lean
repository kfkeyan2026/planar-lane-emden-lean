import FiniteExpansionEvenRootCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem rootTimePartial_factorization {f : P × ℝ → F} (hf : ContDiff ℝ 2 f)
    (he : ∀ p t, f (p,-t) = f (p,t)) (p : P) (t : ℝ) :
    rootTimePartial f (p,t) = (2*t) • evenRootTimeDerivative f (p,t) := by
  have h1 : ContDiff ℝ 1 (rootTimePartial f) := contDiff_rootTimePartial (n := 1) hf
  have hs : ContDiff ℝ 1 (fun t => rootTimePartial f (p,t)) :=
    h1.comp (contDiff_const.prodMk contDiff_id)
  have hz : rootTimePartial f (p,0) = 0 := by
    have hz := rootTimePartial_odd he p 0
    simp only [neg_zero] at hz
    have htwo : (2 : ℝ) • rootTimePartial f (p,0) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hz
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hint := intervalIntegral.integral_deriv_of_contDiffOn_uIcc hs.contDiffOn (a := 0) (b := t)
  have hrad := DifferentialGeometry.Integral.pow_smul_radialIntegral_smul 0
    (fun s => rootTimePartial (rootTimePartial f) (p,s)) (1 : ℝ) t
  simp only [zero_add, pow_one, smul_eq_mul, mul_one, pow_zero, one_smul] at hrad
  change (∫ s in (0 : ℝ)..t, rootTimePartial (rootTimePartial f) (p,s)) =
    rootTimePartial f (p,t) - rootTimePartial f (p,0) at hint
  rw [hz, sub_zero] at hint
  rw [← hint, ← hrad, evenRootTimeDerivative, smul_smul]
  congr 1
  ring

theorem evenRootTimeDerivative_eq {f : P × ℝ → F} (hf : ContDiff ℝ 2 f)
    (he : ∀ p t, f (p,-t) = f (p,t)) (p : P) {t : ℝ} (ht : t ≠ 0) :
    evenRootTimeDerivative f (p,t) = (1 / (2*t)) • rootTimePartial f (p,t) := by
  rw [rootTimePartial_factorization hf he p t, smul_smul]
  rw [one_div_mul_cancel (mul_ne_zero (by norm_num) ht), one_smul]

def evenRootCompose (f : P × ℝ → F) (z : P × ℝ) : F := f (z.1,Real.sqrt z.2)

omit [NormedSpace ℝ P] [NormedSpace ℝ F] [CompleteSpace F] in
theorem evenRootCompose_continuous {f : P × ℝ → F} (hf : Continuous f) :
    Continuous (evenRootCompose f) := by
  exact hf.comp (continuous_fst.prodMk (Real.continuous_sqrt.comp continuous_snd))

theorem evenRootCompose_hasFDerivAt {f : P × ℝ → F} (hf : ContDiff ℝ 2 f)
    (he : ∀ p t, f (p,-t) = f (p,t)) (z : P × ℝ) (hz : 0 < z.2) :
    HasFDerivAt (evenRootCompose f)
      (evenRootDifferential f (z.1,Real.sqrt z.2)) z := by
  have hdiff := hf.differentiable (by norm_num)
  have hsqrt : HasFDerivAt (fun x : P × ℝ => Real.sqrt x.2)
      ((1 / (2*Real.sqrt z.2)) • ContinuousLinearMap.snd ℝ P ℝ) z :=
    (Real.hasDerivAt_sqrt hz.ne').comp_hasFDerivAt z hasFDerivAt_snd
  have hmap : HasFDerivAt (fun x : P × ℝ => (x.1,Real.sqrt x.2))
      ((ContinuousLinearMap.fst ℝ P ℝ).prod
        ((1 / (2*Real.sqrt z.2)) • ContinuousLinearMap.snd ℝ P ℝ)) z :=
    hasFDerivAt_fst.prodMk hsqrt
  have hd := (hdiff (z.1,Real.sqrt z.2)).hasFDerivAt.comp z
    hmap
  suffices hEq : evenRootDifferential f (z.1,Real.sqrt z.2) =
      (fderiv ℝ f (z.1,Real.sqrt z.2)).comp
        ((ContinuousLinearMap.fst ℝ P ℝ).prod
          ((1 / (2*Real.sqrt z.2)) • ContinuousLinearMap.snd ℝ P ℝ)) by
    rw [hEq]
    exact hd
  apply ContinuousLinearMap.ext
  intro v
  change rootParameterPartial f (z.1,Real.sqrt z.2) v.1 +
    v.2 • evenRootTimeDerivative f (z.1,Real.sqrt z.2) =
    fderiv ℝ f (z.1,Real.sqrt z.2) (v.1,(1/(2*Real.sqrt z.2))*v.2)
  rw [rootParameterPartial_eq f hdiff, evenRootTimeDerivative_eq hf he z.1
    (Real.sqrt_pos.mpr hz).ne', rootTimePartial_eq f hdiff]
  simp only [comp_apply, inl_apply]
  rw [show (v.1, (1 / (2*Real.sqrt z.2))*v.2) =
    (v.1,0) + (v.2 * (1 / (2*Real.sqrt z.2))) • ((0 : P),1) by
      ext <;> simp [mul_comm]]
  simp only [map_add, map_smul, smul_smul]

theorem evenRootCompose_hasFDerivWithinAt {f : P × ℝ → F} (hf : ContDiff ℝ 2 f)
    (he : ∀ p t, f (p,-t) = f (p,t)) (z : P × ℝ) :
    HasFDerivWithinAt (evenRootCompose f)
      (evenRootDifferential f (z.1,Real.sqrt z.2)) (univ ×ˢ Ici 0) z := by
  have hd : ∀ z ∈ (univ : Set P) ×ˢ Ioi (0 : ℝ),
      HasFDerivAt (evenRootCompose f)
        (evenRootDifferential f (z.1,Real.sqrt z.2)) z :=
    fun z hz => evenRootCompose_hasFDerivAt hf he z hz.2
  have hc : Continuous (evenRootCompose (evenRootDifferential f)) :=
    evenRootCompose_continuous (contDiff_evenRootDifferential (n := 0) hf).continuous
  have hlim : Tendsto (fderiv ℝ (evenRootCompose f))
      (𝓝[(univ : Set P) ×ˢ Ioi (0 : ℝ)] z)
      (𝓝 (evenRootDifferential f (z.1,Real.sqrt z.2))) := by
    apply hc.continuousAt.continuousWithinAt.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hd x hx).fderiv.symm
  have h := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (convex_univ.prod (convex_Ioi (0 : ℝ))) (isOpen_univ.prod isOpen_Ioi)
    (fun x _ => (evenRootCompose_continuous hf.continuous).continuousAt.continuousWithinAt)
    hlim
  simpa only [closure_prod_eq, closure_univ, closure_Ioi] using h

end RadialPower

#print axioms RadialPower.rootTimePartial_factorization
#print axioms RadialPower.evenRootTimeDerivative_eq
#print axioms RadialPower.evenRootCompose
#print axioms RadialPower.evenRootCompose_continuous
#print axioms RadialPower.evenRootCompose_hasFDerivAt
#print axioms RadialPower.evenRootCompose_hasFDerivWithinAt
