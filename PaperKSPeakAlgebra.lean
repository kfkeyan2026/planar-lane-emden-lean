import PaperKSPeakProduct

set_option autoImplicit false
set_option maxHeartbeats 3500000
noncomputable section
namespace PlanarArxiv.KSPeakAlgebra

/-- Complete real-variable closure of the comparable-exponent peak
argument. The bound is chosen before p,q and both peaks; all powers have
real exponents, and no energy estimate is presumed. -/
theorem uniform_peak_bound (B c d D K : ℝ)
    (hB : 0<B) (hc : 0<c) (hd : 0<d) (hD : 0 ≤ D) (hK : 1 ≤ K) :
    ∃C>0,∀p q M N : ℝ,2 ≤ p → 2 ≤ q → 0<M → 0<N →
      p ≤ K*q → q ≤ K*p →
      M^(q+1) ≤ B*q*N^p → N^(p+1) ≤ B*p*M^q →
      (c/p)*Real.log (d*p*M^q/N) ≤ (M+D)*M^q/N^(p+1) →
      (c/q)*Real.log (d*q*N^p/M) ≤ (N+D)*N^p/M^(q+1) →
      M ≤ C ∧ N ≤ C := by
  let T := max 1 (max (2*(|Real.log B|+|Real.log d|)) (Real.log (D+1)))
  let H := |Real.log B|+1
  let R := max (H+K*T) (max T (64/c^2))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := le_trans (by norm_num) hT1
  have hTlarge : 2*(|Real.log B|+|Real.log d|) ≤ T :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hTD : Real.log (D+1) ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  have hRT : T ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRH : H+K*T ≤ R := le_max_left _ _
  have hRprod : 64/c^2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Real.exp R,Real.exp_pos _,?_⟩
  intro p q M N hp hq hM hN hpq hqp hmassM hmassN hgreenM hgreenN
  have hp0 : 0<p := by linarith
  have hq0 : 0<q := by linarith
  have hm := log_mass_inequality hB hq0 hM hN hmassM
  have hn := log_mass_inequality hB hp0 hN hM hmassN
  have hlogs : Real.log M ≤ R ∧ Real.log N ≤ R := by
    by_cases hx : Real.log M ≤ T
    · exact ⟨hx.trans hRT,(log_peak_bound_of_partner hK hq hp hqp hT0 hx hn).trans hRH⟩
    by_cases hy : Real.log N ≤ T
    · exact ⟨(log_peak_bound_of_partner hK hp hq hpq hT0 hy hm).trans hRH,hy.trans hRT⟩
    have hxT : T ≤ Real.log M := (lt_of_not_ge hx).le
    have hyT : T ≤ Real.log N := (lt_of_not_ge hy).le
    have hx1 : 1 ≤ Real.log M := hT1.trans hxT
    have hy1 : 1 ≤ Real.log N := hT1.trans hyT
    have hDM : D ≤ M := by
      have hh := Real.exp_le_exp.mpr (hTD.trans hxT)
      rw [Real.exp_log (by positivity : 0<D+1),Real.exp_log hM] at hh
      linarith
    have hDN : D ≤ N := by
      have hh := Real.exp_le_exp.mpr (hTD.trans hyT)
      rw [Real.exp_log (by positivity : 0<D+1),Real.exp_log hN] at hh
      linarith
    have hlM := cross_logarithm_lower hp hq (hTlarge.trans hxT) hn
    have hlN := cross_logarithm_lower hq hp (hTlarge.trans hyT) hm
    rw [←log_cross_power_identity hd hp0 hM hN] at hlM
    rw [←log_cross_power_identity hd hq0 hN hM] at hlN
    have hAm := (mul_le_mul_of_nonneg_left hlM (div_nonneg hc.le hp0.le)).trans hgreenM
    have hBn := (mul_le_mul_of_nonneg_left hlN (div_nonneg hc.le hq0.le)).trans hgreenN
    have hprod := log_peak_product_bound hc hD hp0 hq0 hM hN hDM hDN
      (le_trans (by norm_num) hx1) (le_trans (by norm_num) hy1) hAm hBn
    obtain ⟨hxbound,hybound⟩ := factors_le_of_one_le_of_product hx1 hy1 hprod
    exact ⟨hxbound.trans hRprod,hybound.trans hRprod⟩
  constructor
  · calc M=Real.exp (Real.log M) := (Real.exp_log hM).symm
         _ ≤ Real.exp R := Real.exp_le_exp.mpr hlogs.1
  · calc N=Real.exp (Real.log N) := (Real.exp_log hN).symm
         _ ≤ Real.exp R := Real.exp_le_exp.mpr hlogs.2

end PlanarArxiv.KSPeakAlgebra
