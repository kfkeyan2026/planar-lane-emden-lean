import TransportUniformNormalization
import TransportPhysicalWeighted

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set
namespace RadialPower.Residual
open ProjectionCell

/-- Transport of the actual physical sources with errors normalized from
unnormalized geometric and projection remainders. In particular no bound on
the normalized error derivative is an assumption. -/
theorem uniform_unnormalized_transport_source
    {k₀ k₁ m l u σ η R M Cg Cr V : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hσ : 0 ≤ σ) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    (hR : 0 ≤ R) (hM : 0 ≤ M) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr) (hV : 0 ≤ V) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ M →
      1 < p ∧ 1 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
      let δ := Real.exp (-(p*concentrationRate κ+ell))
      let ε := Real.exp (-(p*concentrationRate κ))
      ∀ L v w EU EV RU RV : ℝ → ℝ, ∀ r t dL dV dU dEU dEV dRU dRV : ℝ,
      0 ≤ r → r ≤ R/δ → L t = p*concentrationRate κ+ell →
      v t = a.v r → w t = a.u r →
      HasDerivAt L dL t → HasDerivAt v dV t → HasDerivAt w dU t →
      HasDerivAt EU dEU t → HasDerivAt EV dEV t →
      HasDerivAt RU dRU t → HasDerivAt RV dRV t →
      |dL| ≤ V → |dV| ≤ V → |dU| ≤ V →
      |EU t|+|EV t| ≤ Cg*(δ*r) → |dEU|+|dEV| ≤ Cg*(δ*r) →
      |RU t|+|RV t| ≤ Cr*ε^(m-2)/p → |dRU|+|dRV| ≤ Cr*ε^(m-2)/p →
      let nu := fun τ => normalizedPerturbation (κ*p) (amplitudeU p (κ*p) (L τ)) (EU τ) (RU τ)
      let nv := fun τ => normalizedPerturbation p (amplitudeV p (κ*p) (L τ)) (EV τ) (RV τ)
      (|deriv (physicalSourceIncrement p (κ*p) L v nv) t|+
        |deriv (physicalSourceIncrement (κ*p) p L w nu) t|)/
        (1/(δ^2*(1+r)^(2+σ))) ≤ C*ε^η/p := by
  obtain ⟨K,hK,hNorm⟩ := uniform_physical_normalized_transport hk₀ hk hM hCg hCr hV
  obtain ⟨P,C,hP,hC,hSource⟩ := uniform_physical_transport_source_increment
    hJ hk₀ hk hm hσ hη hη1 hηm hR hK.le hM hV
  refine ⟨max P (max 2 (2/k₀)),C,hP.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ s ell hp hκ hs hell
  have hpP : P ≤ p := (le_max_left _ _).trans hp
  have hp2 : 2 ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hp0 : 0 < p := by linarith
  have hq2 : 2 ≤ κ*p := by
    have hh := (div_le_iff₀ hk₀).mp
      ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
    nlinarith [mul_le_mul_of_nonneg_right hκ.1 hp0.le]
  obtain ⟨hp1,hq1,hSource⟩ := hSource p κ s ell hpP hκ hs hell
  refine ⟨hp1,hq1,?_⟩
  intro a
  dsimp only
  intro L v w EU EV RU RV r t dL dV dU dEU dEV dRU dRV hr hrR hLt hvt hwt
    hL hv hw hEU hEV hRU hRV hdL hdV hdU hE hdE hRem hdRem
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hlam : 0 ≤ concentrationRate κ := by
    dsimp [concentrationRate]
    positivity
  have hNorm := hNorm p κ (concentrationRate κ) ell hp2 hq2 hκ hlam hell
    L EU EV RU RV t dL dEU dEV dRU dRV
    (Real.exp (-(p*concentrationRate κ+ell))*r)
    ((Real.exp (-(p*concentrationRate κ)))^(m-2)) hLt hL hEU hEV hRU hRV
    (mul_nonneg (Real.exp_pos _).le hr)
    (Real.rpow_pos_of_pos (Real.exp_pos _) _).le hdL hE hdE hRem hdRem
  dsimp only at hNorm ⊢
  exact hSource a r t dL dV dU _ _ L v w _ _ hr hrR hLt hvt hwt hL hv hw
    hNorm.2.1.hasDerivAt hNorm.1.hasDerivAt
    hNorm.2.2.2.1 hNorm.2.2.1 hNorm.2.2.2.2.2 hNorm.2.2.2.2.1 hdL hdV hdU

end RadialPower.Residual

