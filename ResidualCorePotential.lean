import ResidualPhysicalPotential
import ResidualLocalWeighted

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- The core geometry gives a true bounded perturbation segment. The
potential discrepancy retains the delta*r factor needed for the truncated
radial integral, and the perturbed potential has the original source decay. -/
theorem uniform_core_potential_bounds {k₀ k₁ m l u R K E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hR : 0 ≤ R) (hK : 0 ≤ K) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      2 ≤ p ∧ 2 ≤ κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let ε := Real.exp (-(p*concentrationRate κ))
      ∀ r eV eU : ℝ, 0 ≤ r → r ≤ R/δ →
      |eV| ≤ K*(δ*r+ε^(m-2)) → |eU| ≤ K*(δ*r+ε^(m-2)) →
      δ^2*(|physicalPotentialFromV p (κ*p) L (a.v r+eV)-physicalPotentialFromV p (κ*p) L (a.v r)|+
        |physicalPotentialFromU p (κ*p) L (a.u r+eU)-physicalPotentialFromU p (κ*p) L (a.u r)|) ≤
        C*(δ*r+ε^(m-2))*(1+r)^(-m) ∧
      δ^2*(|physicalPotentialFromV p (κ*p) L (a.v r+eV)|+
        |physicalPotentialFromU p (κ*p) L (a.u r+eU)|) ≤ C*(1+r)^(-m) := by
  obtain ⟨P,C,hP,hC,h⟩ := uniform_physical_potential_bounds hJ hk₀ hk hm
    (show 0 ≤ K*(R+1) by positivity) hE
  refine ⟨P,C*(2*K+1),hP,by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp2,hq2,ha⟩ := h p κ s ell hp hκ hs hell
  refine ⟨hp2,hq2,?_⟩
  intro a
  dsimp only
  intro r eV eU hr hrR heV heU
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let ε := Real.exp (-(p*concentrationRate κ))
  have hp0 : 0 < p := by linarith
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hlam : 0 ≤ concentrationRate κ := by dsimp [concentrationRate]; positivity
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp0.le hlam))
  have hδ : 0 < δ := Real.exp_pos _
  have heV' := core_perturbation_bounded hδ hr hrR hK hε hε1 (show 0 ≤ m-2 by linarith) heV
  have heU' := core_perturbation_bounded hδ hr hrR hK hε hε1 (show 0 ≤ m-2 by linarith) heU
  obtain ⟨hDiff,hVal⟩ := ha a r eV eU hr heV' heU'
  have htail : 0 ≤ (1+r)^(-m) := Real.rpow_nonneg (by linarith) _
  have hcore : 0 ≤ δ*r+ε^(m-2) := by positivity
  have hePair : |eV|+|eU| ≤ 2*K*(δ*r+ε^(m-2)) := by linarith
  constructor
  · calc
      _ ≤ C*(|eV|+|eU|)*(1+r)^(-m) := hDiff
      _ ≤ C*(2*K*(δ*r+ε^(m-2)))*(1+r)^(-m) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hePair hC.le) htail
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC.le hcore) htail]
  · exact hVal.trans (by nlinarith [mul_nonneg (mul_nonneg hC.le hK) htail])

end RadialPower.Residual
