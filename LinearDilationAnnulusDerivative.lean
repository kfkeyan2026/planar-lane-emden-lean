import LinearDilationRemainder
import LinearPhysicalTailDecomposition
import LinearTranslationAnnulus
import LinearActualDilationPDE
import MatchingAmplitudeRatios

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionCell ProjectionTail ProjectionSpatial LinearInverse
local notation "Plane" => RadialLaplacian.Plane

/-- The true spatial derivatives of the finite-p dilation pair are O(1/p)
on any fixed physical annulus. The leading logarithmic tail cancels exactly,
and the actual remainder and physical cell jets supply every estimate. -/
theorem actual_physical_dilations_annulus_derivative {k₀ k₁ m l u d R E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell| ≤ E →
      2 < p ∧ 2 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,∀ ξ x : Plane,
      d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
      let V := physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
      let Su := fun y => p*(DiskRadialFamily.scalingAlpha p (κ*p)*U y+fderiv ℝ U y (y-ξ))
      let Sv := fun y => p*(DiskRadialFamily.scalingBeta p (κ*p)*V y+fderiv ℝ V y (y-ξ))
      ‖fderiv ℝ Su x‖+‖fderiv ℝ Sv x‖ ≤ C/p := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hrem⟩ := actual_physical_remainder_four_jets (R:=R) hJ hk₀ hk hm hd hE
  obtain ⟨P₁,C₁,hP₁,hC₁,hjets⟩ := actual_physical_cells_positive_jets (R:=R) hJ hk₀ hk hm hd hE
  obtain ⟨P₂,C₂,hP₂,hC₂,hExp⟩ := Matching.scaling_exponents_uniform hk₀ hk
  let low := k₀/(2*(1+k₁))
  have hlow : 0 < low := by dsimp [low]; have h := hk₀.trans_le hk; positivity
  let D := 1/(low*(m-2))
  have hD : 0 < D := by dsimp [D]; positivity
  let C := C₂*C₁+2*(|R|+1)*C₀*D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max P₀ (max P₁ P₂),C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ s ell hpP hκ hs hell
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hpP
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hpP)
  obtain ⟨hp2,hq2,_,hr⟩ := hrem p κ s ell hp₀ hκ hs hell
  obtain ⟨_,_,hj⟩ := hjets p κ s ell hp₁ hκ hs hell
  have hα := hExp p κ hp₂ hκ
  change 0 < DiskRadialFamily.scalingAlpha p (κ*p) ∧
    0 < DiskRadialFamily.scalingBeta p (κ*p) ∧
    DiskRadialFamily.scalingAlpha p (κ*p) ≤ C₂/p ∧
    DiskRadialFamily.scalingBeta p (κ*p) ≤ C₂/p at hα
  refine ⟨hp2,hq2,?_⟩
  intro a ξ x hdx hxR
  dsimp only
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let ε := Real.exp (-(p*concentrationRate κ))
  let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
  let V := physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
  let FU := fun y : Plane => (amplitudeU p (κ*p) L/(κ*p))*
    logTailRemainder a.u (massA a) (tailC a) (‖y-ξ‖/δ)
  let FV := fun y : Plane => (amplitudeV p (κ*p) L/p)*
    logTailRemainder a.v (massB a) (tailD a) (‖y-ξ‖/δ)
  have hp0 : 0 < p := by linarith
  have hδ : 0 < δ := Real.exp_pos _
  have hxne : x ≠ ξ := sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le hdx))
  have hC3 := actual_physical_cells_C3 a hp2 hq2 (amplitudeU p (κ*p) L)
    (amplitudeV p (κ*p) L) hδ ξ
  have hU2 : ContDiffAt ℝ 2 U x := hC3.1.contDiffAt.of_le (by norm_num)
  have hV2 : ContDiffAt ℝ 2 V x := hC3.2.contDiffAt.of_le (by norm_num)
  obtain ⟨hFU,hFV,hFj⟩ := hr a ξ x hdx hxR
  have hUD := dilation_remainder_derivative_bound (α:=DiskRadialFamily.scalingAlpha p (κ*p))
    hp0.le (hxR.trans (le_abs_self R)) hxne hU2 (hFU.of_le (by norm_num))
    (physical_cell_log_decomposition_nhds a.u _ (κ*p) (massA a) (tailC a) L ξ x hxne)
  have hVD := dilation_remainder_derivative_bound (α:=DiskRadialFamily.scalingBeta p (κ*p))
    hp0.le (hxR.trans (le_abs_self R)) hxne hV2 (hFV.of_le (by norm_num))
    (physical_cell_log_decomposition_nhds a.v _ p (massB a) (tailD a) L ξ x hxne)
  rw [abs_of_pos hα.1] at hUD
  rw [abs_of_pos hα.2.1] at hVD
  have h1 : ‖fderiv ℝ U x‖+‖fderiv ℝ V x‖ ≤ C₁/p := by
    simpa only [norm_iteratedFDeriv_one] using hj a ξ x hdx hxR 1 (by omega) (by omega)
  have hF1 : ‖fderiv ℝ FU x‖+‖fderiv ℝ FV x‖ ≤ C₀*ε^(m-2)/p := by
    simpa only [norm_iteratedFDeriv_one] using hFj 1 (by omega)
  have hF2 : ‖iteratedFDeriv ℝ 2 FU x‖+‖iteratedFDeriv ℝ 2 FV x‖ ≤ C₀*ε^(m-2)/p :=
    hFj 2 (by omega)
  have heps : ε^(m-2) ≤ D/p := exponential_power_inverse_bound hp0 hlow
    (concentrationRate_compact_bounds hk₀ hκ).2.1 (by linarith)
  have hcoeff : DiskRadialFamily.scalingAlpha p (κ*p)*‖fderiv ℝ U x‖+
      DiskRadialFamily.scalingBeta p (κ*p)*‖fderiv ℝ V x‖ ≤ (C₂/p)*(C₁/p) := by
    calc
      _ ≤ (C₂/p)*(‖fderiv ℝ U x‖+‖fderiv ℝ V x‖) := by
        nlinarith [mul_le_mul_of_nonneg_right hα.2.2.1 (norm_nonneg (fderiv ℝ U x)),
          mul_le_mul_of_nonneg_right hα.2.2.2 (norm_nonneg (fderiv ℝ V x))]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_pos hC₂ hp0).le
  have hf : ‖fderiv ℝ FU x‖+‖iteratedFDeriv ℝ 2 FU x‖+
      (‖fderiv ℝ FV x‖+‖iteratedFDeriv ℝ 2 FV x‖) ≤ 2*C₀*D/p^2 := by
    have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left heps hC₀.le) hp0.le
    have heq : C₀*(D/p)/p=C₀*D/p^2 := by ring
    rw [heq] at hh
    calc
      _ = (‖fderiv ℝ FU x‖+‖fderiv ℝ FV x‖)+
          (‖iteratedFDeriv ℝ 2 FU x‖+‖iteratedFDeriv ℝ 2 FV x‖) := by ring
      _ ≤ C₀*D/p^2+C₀*D/p^2 := add_le_add (hF1.trans hh) (hF2.trans hh)
      _ = _ := by ring
  change ‖fderiv ℝ (fun y => p*(DiskRadialFamily.scalingAlpha p (κ*p)*U y+fderiv ℝ U y (y-ξ))) x‖+
    ‖fderiv ℝ (fun y => p*(DiskRadialFamily.scalingBeta p (κ*p)*V y+fderiv ℝ V y (y-ξ))) x‖ ≤ C/p
  calc
    _ ≤ p*((C₂/p)*(C₁/p)+(|R|+1)*(2*C₀*D/p^2)) := by
      have hh := mul_le_mul_of_nonneg_left hf (show 0 ≤ |R|+1 by positivity)
      have ht := mul_le_mul_of_nonneg_left (add_le_add hcoeff hh) hp0.le
      nlinarith only [hUD,hVD,ht]
    _ = C/p := by dsimp [C]; field_simp

end RadialPower.ProjectedLinear
