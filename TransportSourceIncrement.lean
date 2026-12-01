import ResidualLocalWeighted
import TransportResidualDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
open scoped Topology ContDiff
namespace RadialPower.Residual

/-- Exact derivative of the nonlinear source difference, retaining the
transported error derivative rather than discarding it. -/
theorem source_increment_hasDerivAt {F v e : ℝ → ℝ} {t vd ed : ℝ}
    (hF : Differentiable ℝ F)
    (hv : HasDerivAt v vd t) (he : HasDerivAt e ed t) :
    HasDerivAt (fun s => F (v s+e s)-F (v s))
      ((deriv F (v t+e t)-deriv F (v t))*vd + deriv F (v t+e t)*ed) t := by
  convert! ((hF (v t+e t)).hasDerivAt.comp t (hv.add he)).sub
    ((hF (v t)).hasDerivAt.comp t hv) using 1
  ring

theorem transport_increment_abs_bound {a b c d v e D : ℝ}
    (_hD : 0 ≤ D) (ha : |a| ≤ D) (hv : |v| ≤ D) :
    |a*b+c*v+d*e| ≤ D*(|b|+|c|)+|d| * |e| := by
  calc
    _ ≤ |a*b+c*v|+|d*e| := abs_add_le _ _
    _ ≤ (|a*b|+|c*v|)+|d*e| := add_le_add (abs_add_le _ _) le_rfl
    _ = |a| * |b|+|c| * |v|+|d| * |e| := by simp only [abs_mul]
    _ ≤ D*|b|+|c| * D+|d| * |e| := by gcongr
    _ = _ := by ring

/-- The actual normalized finite-profile source difference retains its
small weighted bound under bounded transport velocities, provided the
transported geometric error has its original small physical-core size.
Both nonlinear argument derivatives are supplied by the finite-profile
decay theorems, including shifts crossing a positive-part threshold. -/
theorem uniform_weighted_transport_source_increment
    {k₀ k₁ m l u σ η R K D V : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hm : 2 < m) (hσ : 0 ≤ σ) (hη : 0 < η) (hη1 : η < 1)
    (hηm : η ≤ m-2-σ) (hR : 0 ≤ R) (hK : 0 ≤ K) (hD : 0 ≤ D) (hV : 0 ≤ V) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      ∀ a : PowerSolution p (κ*p) s, ∀ r δ ε eV eU dV dU deV deU cV cU : ℝ,
      0 ≤ r → 0 < δ → δ ≤ 1 → 0 < ε → ε ≤ 1 → δ ≤ D*ε → r ≤ R/δ →
      |eV| ≤ K*(δ*r+ε^(m-2)) → |eU| ≤ K*(δ*r+ε^(m-2)) →
      |deV| ≤ K*(δ*r+ε^(m-2)) → |deU| ≤ K*(δ*r+ε^(m-2)) →
      |dV| ≤ V → |dU| ≤ V → |cV| ≤ V → |cU| ≤ V →
      (|cV*(powerSource p (a.v r+eV)-powerSource p (a.v r)) +
          (deriv (powerSource p) (a.v r+eV)-deriv (powerSource p) (a.v r))*dV +
          deriv (powerSource p) (a.v r+eV)*deV| +
        |cU*(powerSource (κ*p) (a.u r+eU)-powerSource (κ*p) (a.u r)) +
          (deriv (powerSource (κ*p)) (a.u r+eU)-deriv (powerSource (κ*p)) (a.u r))*dU +
          deriv (powerSource (κ*p)) (a.u r+eU)*deU|) *
        (1+r)^(2+σ) ≤ C*ε^η := by
  obtain ⟨P₀,A,hP₀,hA,hInc⟩ := uniform_weighted_source_perturbation hJ hk₀ hm hσ hη hη1
    hηm hR hK hD
  obtain ⟨P₁,B,_hP₁,hB,hDecay⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 1
    (show 0 ≤ K*(R+1) by positivity)
  let Q := (R+1)*D^η+1
  refine ⟨max P₀ P₁,2*V*A+2*B*K*Q+1,hP₀.trans_le (le_max_left _ _),by
    dsimp [Q]; positivity,?_⟩
  intro p κ s hp hκ hs a r δ ε eV eU dV dU deV deU cV cU hr hδ hδ1 hε hε1 hδε hrR
    heV heU hdeV hdeU hdV hdU hcV hcU
  have hI := (hInc p κ s ((le_max_left _ _).trans hp) hκ hs).2.2.2.2 a
    r δ ε eV eU hr hδ hδ1 hε hε1 hδε hrR heV heU
  have hI0 := hI 0 (by omega)
  have hI1 := hI 1 (by omega)
  simp only [iteratedDeriv_zero,iteratedDeriv_one] at hI0 hI1
  have heV' := core_perturbation_bounded hδ hr hrR hK hε hε1 (by linarith : 0 ≤ m-2) heV
  have heU' := core_perturbation_bounded hδ hr hrR hK hε hε1 (by linarith : 0 ≤ m-2) heU
  have hdec := (hDecay p κ s ((le_max_right _ _).trans hp) hκ hs).2.2.2.2.2.2 a
    1 (by omega) r hr eV eU heV' heU'
  simp only [iteratedDeriv_one] at hdec
  have hweight : 0 ≤ (1+r)^(2+σ) := Real.rpow_nonneg (by linarith) _
  have hsmall : 0 ≤ δ*r+ε^(m-2) := by positivity
  have hlast : |deriv (powerSource p) (a.v r+eV)| * |deV| +
      |deriv (powerSource (κ*p)) (a.u r+eU)| * |deU| ≤
      B*K*(δ*r+ε^(m-2))*(1+r)^(-m) := by
    calc
      _ ≤ |deriv (powerSource p) (a.v r+eV)| * (K*(δ*r+ε^(m-2))) +
          |deriv (powerSource (κ*p)) (a.u r+eU)| * (K*(δ*r+ε^(m-2))) := by gcongr
      _ = (|deriv (powerSource p) (a.v r+eV)|+
          |deriv (powerSource (κ*p)) (a.u r+eU)|)*(K*(δ*r+ε^(m-2))) := by ring
      _ ≤ (B*(1+r)^(-m))*(K*(δ*r+ε^(m-2))) :=
        mul_le_mul_of_nonneg_right hdec (mul_nonneg hK hsmall)
      _ = _ := by ring
  have hw := residual_weighted_radius_sum hδ hδ1 hr hR hrR hη hη1 hηm
    (by linarith : η ≤ m-2) hD hε hε1 hδε
  have hpow : (1+r)^(-m)*(1+r)^(2+σ) = 1/(1+r)^(m-2-σ) := by
    rw [← Real.rpow_add (by linarith : 0 < 1+r), show -m+(2+σ)=-(m-2-σ) by ring,
      Real.rpow_neg (by linarith : 0 ≤ 1+r), one_div]
  have hlastW := mul_le_mul_of_nonneg_right hlast hweight
  have hex : B*K*(δ*r+ε^(m-2))*(1+r)^(-m)*(1+r)^(2+σ) =
      B*K*(δ*r/(1+r)^(m-2-σ)+ε^(m-2)/(1+r)^(m-2-σ)) := by
    calc
      _ = B*K*(δ*r+ε^(m-2))*((1+r)^(-m)*(1+r)^(2+σ)) := by ring
      _ = _ := by rw [hpow]; ring
  rw [hex] at hlastW
  have htail := hlastW.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg hB.le hK))
  have hleft := add_le_add
    (transport_increment_abs_bound (b := powerSource p (a.v r+eV)-powerSource p (a.v r))
      (c := deriv (powerSource p) (a.v r+eV)-deriv (powerSource p) (a.v r))
      (d := deriv (powerSource p) (a.v r+eV)) (e := deV) hV hcV hdV)
    (transport_increment_abs_bound
      (b := powerSource (κ*p) (a.u r+eU)-powerSource (κ*p) (a.u r))
      (c := deriv (powerSource (κ*p)) (a.u r+eU)-deriv (powerSource (κ*p)) (a.u r))
      (d := deriv (powerSource (κ*p)) (a.u r+eU)) (e := deU) hV hcU hdU)
  have hbound := mul_le_mul_of_nonneg_right hleft hweight
  have hboth := add_le_add (mul_le_mul_of_nonneg_left hI0 hV)
    (mul_le_mul_of_nonneg_left hI1 hV)
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hep : 0 ≤ ε^η := Real.rpow_nonneg hε.le _
  dsimp [Q] at htail ⊢
  nlinarith [mul_nonneg (mul_nonneg hB.le hK) hQ]

end RadialPower.Residual
