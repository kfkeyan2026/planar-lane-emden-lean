import ProjectionActualSourceDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionTail

private theorem actual_composition_second
    {F v : ℝ → ℝ} (hF : ContDiff ℝ 2 F)
    (hv : ∀ t : ℝ, 0 < t → HasDerivAt v (deriv v t) t)
    {r : ℝ} (hr : 0 < r) (hvv : DifferentiableAt ℝ (deriv v) r) :
    DifferentiableAt ℝ (fun t => F (v t)) r ∧
    DifferentiableAt ℝ (deriv (fun t => F (v t))) r ∧
    deriv (deriv (fun t => F (v t))) r =
      deriv (deriv F) (v r) * (deriv v r)^2 +
        deriv F (v r) * deriv (deriv v) r := by
  have hFd : ContDiff ℝ 1 (deriv F) := hF.deriv'
  have hfirst : ∀ t : ℝ, 0 < t →
      HasDerivAt (fun x => F (v x)) (deriv F (v t) * deriv v t) t := by
    intro t ht
    exact (hF.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.comp t (hv t ht)
  have he :
      deriv (fun t => F (v t)) =ᶠ[𝓝 r]
        (fun t => deriv F (v t) * deriv v t) := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact (hfirst t ht).deriv
  have hd :
      HasDerivAt (fun t => deriv F (v t) * deriv v t)
        (deriv (deriv F) (v r) * deriv v r * deriv v r +
          deriv F (v r) * deriv (deriv v) r) r :=
    ((hFd.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.comp r
      (hv r hr)).mul hvv.hasDerivAt
  have hactual := hd.congr_of_eventuallyEq he
  refine ⟨(hfirst r hr).differentiableAt, hactual.differentiableAt, ?_⟩
  rw [hactual.deriv]
  ring

theorem uniform_actual_source_second_radial_bounds {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      2 < p ∧ 2 < κ*p ∧ -(κ*p) < s ∧
      ∀ a : PowerSolution p (κ*p) s,
        (∀ t : ℝ, 0 < t →
          DifferentiableAt ℝ (fun x => powerSource p (a.v x)) t ∧
          DifferentiableAt ℝ (fun x => powerSource (κ*p) (a.u x)) t ∧
          DifferentiableAt ℝ (deriv (fun x => powerSource p (a.v x))) t ∧
          DifferentiableAt ℝ (deriv (fun x => powerSource (κ*p) (a.u x))) t) ∧
        ∀ r ≥ 1,
          |deriv (deriv (fun t => powerSource p (a.v t))) r| +
            |deriv (deriv (fun t => powerSource (κ*p) (a.u t))) r| ≤
              C*r^(-m-2) := by
  obtain ⟨P₀,A,hP₀,hA,hactual⟩ :=
    uniform_actual_source_radial_bounds hJ hk₀ hm
  obtain ⟨P₁,D,hP₁,hD,hargs⟩ :=
    hJ.uniform_shifted_argument_decay hk₀ hm 2 (H := 0) le_rfl
  let C : ℝ := 2*D*(A^2+2*A)+1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨_,_,hstart,ha⟩ :=
    hactual p κ s ((le_max_left _ _).trans hp) hκ hs
  obtain ⟨_,_,hp2,hq2,hcp,hcq,harg⟩ :=
    hargs p κ s ((le_max_right _ _).trans hp) hκ hs
  refine ⟨by simpa using hp2,by simpa using hq2,hstart,?_⟩
  intro a
  have hv : ∀ t : ℝ, 0 < t → HasDerivAt a.v (deriv a.v t) t := by
    intro t ht
    have hh := a.equation_v.derivative t ht.le
    rwa [a.equation_v.slope_eq_deriv ht.le] at hh
  have hu : ∀ t : ℝ, 0 < t → HasDerivAt a.u (deriv a.u t) t := by
    intro t ht
    have hh := a.equation_u.derivative t ht.le
    rwa [a.equation_u.slope_eq_deriv ht.le] at hh
  have hvcomp (t : ℝ) (ht : 0 < t) :=
    actual_composition_second hcp hv (r := t) ht
      (powerSolution_second_order a ht).2.differentiableAt
  have hucomp (t : ℝ) (ht : 0 < t) :=
    actual_composition_second hcq hu (r := t) ht
      (powerSolution_second_order a ht).1.differentiableAt
  refine ⟨?_,?_⟩
  · intro t ht
    exact ⟨(hvcomp t ht).1,(hucomp t ht).1,
      (hvcomp t ht).2.1,(hucomp t ht).2.1⟩
  intro r hr
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  obtain ⟨_,_,_,hbound⟩ := ha a
  obtain ⟨hslopes,hsources,_,_,_⟩ := hbound r hr
  have hpow : (1+r)^(-m) ≤ r^(-m) :=
    Real.rpow_le_rpow_of_nonpos hr0 (by linarith) (by linarith)
  have harg1 :
      |deriv (powerSource p) (a.v r)| +
        |deriv (powerSource (κ*p)) (a.u r)| ≤ D*r^(-m) := by
    have hh := harg a 1 (by omega) r hr0.le 0 0 (by simp) (by simp)
    simp only [iteratedDeriv_one,add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hpow hD.le)
  have harg2 :
      |deriv (deriv (powerSource p)) (a.v r)| +
        |deriv (deriv (powerSource (κ*p))) (a.u r)| ≤ D*r^(-m) := by
    have hh := harg a 2 le_rfl r hr0.le 0 0 (by simp) (by simp)
    simpa [iteratedDeriv_succ,iteratedDeriv_one,add_zero] using
      hh.trans (mul_le_mul_of_nonneg_left hpow hD.le)
  have hdecay : r^(-m) ≤ r^(-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  have hdecay' : r^(-m) ≤ 1/r^2 := by
    simpa [Real.rpow_neg hr0.le,Real.rpow_two,one_div] using hdecay
  have hsecond :
      |deriv (deriv a.v) r| + |deriv (deriv a.u) r| ≤ 2*A/r^2 := by
    rw [(powerSolution_second_order a hr0).2.deriv,
      (powerSolution_second_order a hr0).1.deriv]
    have hvabs :
        |-powerSource (κ*p) (a.u r) - deriv a.v r/r| ≤
          |powerSource (κ*p) (a.u r)| + |deriv a.v r|/r := by
      simpa only [sub_zero, zero_sub, abs_neg, abs_div, abs_of_pos hr0] using
        (abs_sub_le (-powerSource (κ*p) (a.u r)) 0 (deriv a.v r/r))
    have huabs :
        |-powerSource p (a.v r) - deriv a.u r/r| ≤
          |powerSource p (a.v r)| + |deriv a.u r|/r := by
      simpa only [sub_zero, zero_sub, abs_neg, abs_div, abs_of_pos hr0] using
        (abs_sub_le (-powerSource p (a.v r)) 0 (deriv a.u r/r))
    calc
      _ ≤ (|powerSource p (a.v r)|+|powerSource (κ*p) (a.u r)|) +
          (|deriv a.u r|+|deriv a.v r|)/r := by
            rw [add_div]
            linarith
      _ ≤ A*r^(-m)+(A/r)/r :=
        add_le_add hsources (div_le_div_of_nonneg_right hslopes hr0.le)
      _ ≤ A*(1/r^2)+(A/r)/r := by
        exact add_le_add (mul_le_mul_of_nonneg_left hdecay' hA.le) le_rfl
      _ = 2*A/r^2 := by ring
  have hvr : |deriv a.v r| ≤ A/r := by
    linarith [abs_nonneg (deriv a.u r)]
  have hur : |deriv a.u r| ≤ A/r := by
    linarith [abs_nonneg (deriv a.v r)]
  have hsqv : (deriv a.v r)^2 ≤ (A/r)^2 := by
    nlinarith [sq_abs (deriv a.v r),abs_nonneg (deriv a.v r)]
  have hsqu : (deriv a.u r)^2 ≤ (A/r)^2 := by
    nlinarith [sq_abs (deriv a.u r),abs_nonneg (deriv a.u r)]
  have hvv : |deriv (deriv a.v) r| ≤ 2*A/r^2 := by
    linarith [abs_nonneg (deriv (deriv a.u) r)]
  have huu : |deriv (deriv a.u) r| ≤ 2*A/r^2 := by
    linarith [abs_nonneg (deriv (deriv a.v) r)]
  have hD0 : 0 ≤ D*r^(-m) := by positivity
  have hlocal (F w : ℝ → ℝ)
      (hid : deriv (deriv (fun t => F (w t))) r =
        deriv (deriv F) (w r)*(deriv w r)^2 +
          deriv F (w r)*deriv (deriv w) r)
      (h1 : |deriv F (w r)| ≤ D*r^(-m))
      (h2 : |deriv (deriv F) (w r)| ≤ D*r^(-m))
      (hsq : (deriv w r)^2 ≤ (A/r)^2)
      (hww : |deriv (deriv w) r| ≤ 2*A/r^2) :
      |deriv (deriv (fun t => F (w t))) r| ≤
        D*r^(-m)*((A/r)^2+2*A/r^2) := by
    rw [hid]
    calc
      _ ≤ |deriv (deriv F) (w r)*(deriv w r)^2| +
          |deriv F (w r)*deriv (deriv w) r| := abs_add_le _ _
      _ = |deriv (deriv F) (w r)| * (deriv w r)^2 +
          |deriv F (w r)| * |deriv (deriv w) r| := by
            simp only [abs_mul, abs_pow, sq_abs]
      _ ≤ (D*r^(-m))*(A/r)^2+(D*r^(-m))*(2*A/r^2) :=
        add_le_add
          (mul_le_mul h2 hsq (sq_nonneg _) hD0)
          (mul_le_mul h1 hww (abs_nonneg _) hD0)
      _ = _ := by ring
  have hV := hlocal (powerSource p) a.v (hvcomp r hr0).2.2
    (by linarith [abs_nonneg (deriv (powerSource (κ*p)) (a.u r))])
    (by linarith [abs_nonneg (deriv (deriv (powerSource (κ*p))) (a.u r))])
    hsqv hvv
  have hU := hlocal (powerSource (κ*p)) a.u (hucomp r hr0).2.2
    (by linarith [abs_nonneg (deriv (powerSource p) (a.v r))])
    (by linarith [abs_nonneg (deriv (deriv (powerSource p)) (a.v r))])
    hsqu huu
  have hpower : r^(-m-2) = r^(-m)/r^2 := by
    rw [show -m-2 = (-m-1)-1 by ring,
      Real.rpow_sub_one hr0.ne',Real.rpow_sub_one hr0.ne']
    ring
  calc
    _ ≤ 2*(D*r^(-m)*((A/r)^2+2*A/r^2)) := by linarith
    _ = (2*D*(A^2+2*A))*r^(-m-2) := by rw [hpower]; ring
    _ ≤ C*r^(-m-2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
      dsimp [C]
      linarith

end RadialPower.ProjectionTail
