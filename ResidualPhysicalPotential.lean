import ResidualPhysicalPower
import ResidualSourcePerturbation
import ResidualPotentialPrefactors

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

def physicalPotentialFromV (p q L v : ℝ) : ℝ :=
  p*(max ((amplitudeV p q L/p)*(p+v)) 0)^(p-1)

def physicalPotentialFromU (p q L u : ℝ) : ℝ :=
  q*(max ((amplitudeU p q L/q)*(q+u)) 0)^(q-1)

theorem paired_coefficient_bound {a b M u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haM : a ≤ M) (hbM : b ≤ M) :
    |a*u|+|b*v| ≤ M*(|u|+|v|) := by
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right haM (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hbM (abs_nonneg _))

/-- Both the physical potential decay and its genuine nonlinear increment
follow from the actual first and second normalized-source derivatives.
The amplitude-ratio constants precede every physical parameter and profile. -/
theorem uniform_physical_potential_bounds {k₀ k₁ m l u H E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hH : 0 ≤ H) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      2 ≤ p ∧ 2 ≤ κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      ∀ r eV eU : ℝ, 0 ≤ r → |eV| ≤ H → |eU| ≤ H →
      δ^2*(|physicalPotentialFromV p (κ*p) L (a.v r+eV)-physicalPotentialFromV p (κ*p) L (a.v r)|+
        |physicalPotentialFromU p (κ*p) L (a.u r+eU)-physicalPotentialFromU p (κ*p) L (a.u r)|) ≤
        C*(|eV|+|eU|)*(1+r)^(-m) ∧
      δ^2*(|physicalPotentialFromV p (κ*p) L (a.v r+eV)|+
        |physicalPotentialFromU p (κ*p) L (a.u r+eU)|) ≤ C*(1+r)^(-m) := by
  obtain ⟨P₁,C₁,hP₁,hC₁,hDiff⟩ := uniform_source_perturbation hJ hk₀ hm 1 hH
  obtain ⟨P₂,C₂,_hP₂,hC₂,hDecay⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 1 hH
  obtain ⟨P₃,M,_hP₃,hM,hRatios⟩ := actual_potential_prefactors_uniform hk₀ hk hE
  refine ⟨max P₁ (max P₂ P₃),M*(C₁+C₂),hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  have hp₁ : P₁ ≤ p := (le_max_left _ _).trans hp
  have hp₂ : P₂ ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp₃ : P₃ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨hp2,hq2,ha,haM,hb,hbM⟩ := hRatios p κ ell hp₃ hκ hell
  obtain ⟨hp1,hq1,_hf,_hg,hDiff⟩ := hDiff p κ s hp₁ hκ hs
  obtain ⟨_,_,_,_,_,_,hDecay⟩ := hDecay p κ s hp₂ hκ hs
  refine ⟨hp2,hq2,?_⟩
  intro a
  dsimp only
  intro r eV eU hr heV heU
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let cu := p*amplitudeU p (κ*p) L/((κ*p)*amplitudeV p (κ*p) L)
  let cv := (κ*p)*amplitudeV p (κ*p) L/(p*amplitudeU p (κ*p) L)
  have hscale (z w : ℝ) :
      δ^2*physicalPotentialFromV p (κ*p) L z = cu*deriv (powerSource p) z ∧
      δ^2*physicalPotentialFromU p (κ*p) L w = cv*deriv (powerSource (κ*p)) w :=
    (actual_physical_power_factors hp1 hq1 L z w).2.2
  have he := hscale (a.v r+eV) (a.u r+eU)
  have hz := hscale (a.v r) (a.u r)
  have hdiff :
      |deriv (powerSource p) (a.v r+eV)-deriv (powerSource p) (a.v r)|+
      |deriv (powerSource (κ*p)) (a.u r+eU)-deriv (powerSource (κ*p)) (a.u r)| ≤
        C₁*(|eV|+|eU|)*(1+r)^(-m) := by
    simpa only [iteratedDeriv_one] using hDiff a 1 le_rfl r hr eV eU heV heU
  have hdec : |deriv (powerSource p) (a.v r+eV)|+|deriv (powerSource (κ*p)) (a.u r+eU)| ≤
      C₂*(1+r)^(-m) := by
    simpa only [iteratedDeriv_one] using hDecay a 1 le_rfl r hr eV eU heV heU
  have htail : 0 ≤ (1+r)^(-m) := Real.rpow_nonneg (by linarith) _
  have hDiffScale : δ^2*(|physicalPotentialFromV p (κ*p) L (a.v r+eV)-physicalPotentialFromV p (κ*p) L (a.v r)|+
      |physicalPotentialFromU p (κ*p) L (a.u r+eU)-physicalPotentialFromU p (κ*p) L (a.u r)|) =
      |cu*(deriv (powerSource p) (a.v r+eV)-deriv (powerSource p) (a.v r))|+
      |cv*(deriv (powerSource (κ*p)) (a.u r+eU)-deriv (powerSource (κ*p)) (a.u r))| := by
    rw [mul_add,←abs_of_nonneg (sq_nonneg δ),←abs_mul,←abs_mul,
      mul_sub,mul_sub,he.1,he.2,hz.1,hz.2,←mul_sub,←mul_sub]
  have hValScale : δ^2*(|physicalPotentialFromV p (κ*p) L (a.v r+eV)|+
      |physicalPotentialFromU p (κ*p) L (a.u r+eU)|) =
      |cu*deriv (powerSource p) (a.v r+eV)|+|cv*deriv (powerSource (κ*p)) (a.u r+eU)| := by
    rw [mul_add,←abs_of_nonneg (sq_nonneg δ),←abs_mul,←abs_mul,he.1,he.2]
  constructor
  · change δ^2*_ ≤ _
    rw [hDiffScale]
    calc
      _ ≤ M*(_+_) := paired_coefficient_bound ha hb haM hbM
      _ ≤ M*(C₁*(|eV|+|eU|)*(1+r)^(-m)) := mul_le_mul_of_nonneg_left hdiff hM.le
      _ ≤ _ := by
        have hh := mul_nonneg (mul_nonneg (mul_nonneg hM.le hC₂.le)
          (add_nonneg (abs_nonneg eV) (abs_nonneg eU))) htail
        nlinarith
  · change δ^2*_ ≤ _
    rw [hValScale]
    calc
      _ ≤ M*(_+_) := paired_coefficient_bound ha hb haM hbM
      _ ≤ M*(C₂*(1+r)^(-m)) := mul_le_mul_of_nonneg_left hdec hM.le
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hM.le hC₁.le) htail]

end RadialPower.Residual
