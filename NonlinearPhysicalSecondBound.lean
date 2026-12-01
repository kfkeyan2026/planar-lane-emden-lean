import NonlinearPhysicalSecondDerivative
import ResidualPhysicalPotential

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- Actual amplitude factors convert the proved normalized second derivative
decay to a physical bound with precisely one factor of p. -/
theorem uniform_physical_second_derivative {k₀ k₁ m l u H E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hH : 0 ≤ H) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      2 < p ∧ 2 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let A := amplitudeU p (κ*p) L
      let B := amplitudeV p (κ*p) L
      ∀ r eV eU : ℝ, 0 ≤ r → |eV| ≤ H → |eU| ≤ H →
      δ^2*(|deriv (deriv (fun t : ℝ => (max t 0)^p)) ((B/p)*(p+a.v r+eV))|+
        |deriv (deriv (fun t : ℝ => (max t 0)^(κ*p))) ((A/(κ*p))*(κ*p+a.u r+eU))|) ≤
        C*p*(1+r)^(-m) := by
  obtain ⟨P₁,D,hP₁,hD,hDecay⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 2 hH
  obtain ⟨P₂,M,_hP₂,hM,hRatios⟩ := actual_potential_prefactors_uniform hk₀ hk hE
  let b : ℝ := Real.exp (-(2*E+2/k₀+2*k₁+1))
  have hb : 0 < b := Real.exp_pos _
  have hk₁ : 0 < k₁ := hk₀.trans_le hk
  refine ⟨max P₁ P₂,M*((1+k₁)/b)*D,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨_,_,hp2,hq2,_hfp,_hfq,hdec⟩ := hDecay p κ s ((le_max_left _ _).trans hp) hκ hs
  have hp2' : 2 < p := by simpa using hp2
  have hq2' : 2 < κ*p := by simpa using hq2
  obtain ⟨_,_,ha,haM,hc,hcM⟩ := hRatios p κ ell ((le_max_right _ _).trans hp) hκ hell
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hlam : 0 ≤ concentrationRate κ := by dsimp [concentrationRate]; positivity
  obtain ⟨hbA,hbB⟩ := (uniform_compact_amplitude_lower k₀ k₁ E hk₀ hk hE).2
    p κ (concentrationRate κ) ell hp2'.le hq2'.le hκ hlam hell
  let L := p*concentrationRate κ+ell
  let A := amplitudeU p (κ*p) L
  let B := amplitudeV p (κ*p) L
  have hA : 0 < A := hb.trans_le hbA
  have hB : 0 < B := hb.trans_le hbB
  have hpB : p/B ≤ ((1+k₁)/b)*p := by
    calc
      _ ≤ p/b := div_le_div_of_nonneg_left hp0.le hb hbB
      _ ≤ ((1+k₁)/b)*p := by
        calc
          _ ≤ p/b + k₁*p/b := le_add_of_nonneg_right (by positivity)
          _ = _ := by ring
  have hqA : (κ*p)/A ≤ ((1+k₁)/b)*p := by
    calc
      _ ≤ (κ*p)/b := div_le_div_of_nonneg_left (mul_nonneg hk0.le hp0.le) hb hbA
      _ ≤ (k₁*p)/b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hκ.2 hp0.le) hb.le
      _ ≤ ((1+k₁)/b)*p := by
        calc
          _ ≤ p/b + k₁*p/b := le_add_of_nonneg_left (by positivity)
          _ = _ := by ring
  have hca : p*A/((κ*p)*B)*(p/B) ≤ M*(((1+k₁)/b)*p) :=
    mul_le_mul haM hpB (div_nonneg hp0.le hB.le) hM.le
  have hcb : (κ*p)*B/(p*A)*((κ*p)/A) ≤ M*(((1+k₁)/b)*p) :=
    mul_le_mul hcM hqA (div_nonneg (mul_nonneg hk0.le hp0.le) hA.le) hM.le
  refine ⟨hp2',hq2',?_⟩
  intro a
  dsimp only
  intro r eV eU hr heV heU
  have hdec' : |deriv (deriv (powerSource p)) (a.v r+eV)|+
      |deriv (deriv (powerSource (κ*p))) (a.u r+eU)| ≤ D*(1+r)^(-m) := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hdec a 2 le_rfl r hr eV eU heV heU
  have hscale := actual_physical_second_derivative_factors hp2' hq2' L (a.v r+eV) (a.u r+eU)
  simp only [← add_assoc] at hscale
  rw [mul_add,← abs_of_nonneg (sq_nonneg (Real.exp (-L))),← abs_mul,← abs_mul,hscale.1,hscale.2]
  calc
    _ ≤ (M*(((1+k₁)/b)*p))*(_+_) :=
      paired_coefficient_bound (mul_nonneg ha (div_nonneg hp0.le hB.le))
        (mul_nonneg hc (div_nonneg (mul_nonneg hk0.le hp0.le) hA.le)) hca hcb
    _ ≤ (M*(((1+k₁)/b)*p))*(D*(1+r)^(-m)) :=
      mul_le_mul_of_nonneg_left hdec' (by positivity)
    _ = _ := by ring

end RadialPower.Residual
