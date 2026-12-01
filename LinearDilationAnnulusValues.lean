import LinearMatchedCellsAnnulus
import LinearDilationValue
import LinearDilationAnnulusDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionCell ProjectionTail ProjectionSpatial LinearInverse Matching Geometric
local notation "Plane" => RadialLaplacian.Plane

/-- At fixed physical radius the actual finite-p dilation modes equal their
negative amplitude-weighted masses up to O(1/p). All constants are uniform
before the exponent, ratio, matching shifts, and spatial variables. -/
theorem actual_matched_dilations_annulus_values {k₀ k₁ m l u d R E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ →
      2 < p ∧ 2 < κ*p ∧ ∀ hp : 1 < p,∀ hq : 1 < κ*p,∀ t ell : ℝ,
      |t| ≤ E → |ell| ≤ E → ∀ ξ x : Plane,d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      let a := matchedProfile p κ t hp hq
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      let AU := amplitudeU p (κ*p) L/(κ*p)
      let AV := amplitudeV p (κ*p) L/p
      let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
      let V := physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
      let Su := fun y => p*(DiskRadialFamily.scalingAlpha p (κ*p)*U y+fderiv ℝ U y (y-ξ))
      let Sv := fun y => p*(DiskRadialFamily.scalingBeta p (κ*p)*V y+fderiv ℝ V y (y-ξ))
      |Su x+p*AU*massA a|+|Sv x+p*AV*massB a| ≤ C/p := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hrem⟩ := actual_physical_remainder_four_jets (R:=R) hJ hk₀ hk hm hd hE
  obtain ⟨P₁,C₁,hP₁,hC₁,hval⟩ := actual_matched_cells_annulus_values (R:=R) hJ hk₀ hk hm hd hE
  obtain ⟨P₂,C₂,hP₂,hC₂,hExp⟩ := Matching.scaling_exponents_uniform hk₀ hk
  obtain ⟨P₃,hP₃,hshift⟩ := hJ.uniform_shift hk₀ hk hE
  let low := k₀/(2*(1+k₁))
  have hlow : 0 < low := by
    have hk₁ := hk₀.trans_le hk
    dsimp [low]
    positivity
  let D := 1/(low*(m-2))
  have hD : 0 < D := by dsimp [D]; positivity
  let C := C₂*C₁+(|R|+1)*C₀*D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max P₀ (max P₁ (max P₂ P₃)),C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  have hp₀ := (le_max_left P₀ (max P₁ (max P₂ P₃))).trans hpP
  have hpRest := (le_max_right P₀ (max P₁ (max P₂ P₃))).trans hpP
  have hp₁ := (le_max_left P₁ (max P₂ P₃)).trans hpRest
  have hpRest₂ := (le_max_right P₁ (max P₂ P₃)).trans hpRest
  have hp₂ := (le_max_left P₂ P₃).trans hpRest₂
  have hp₃ := (le_max_right P₂ P₃).trans hpRest₂
  obtain ⟨hp2,hq2,hv⟩ := hval p κ hp₁ hκ
  have hα := hExp p κ hp₂ hκ
  change 0 < DiskRadialFamily.scalingAlpha p (κ*p) ∧
    0 < DiskRadialFamily.scalingBeta p (κ*p) ∧
    DiskRadialFamily.scalingAlpha p (κ*p) ≤ C₂/p ∧
    DiskRadialFamily.scalingBeta p (κ*p) ≤ C₂/p at hα
  refine ⟨hp2,hq2,?_⟩
  intro hp hq t ell ht hell ξ x hdx hxR
  dsimp only
  let a := matchedProfile p κ t hp hq
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let ε := Real.exp (-(p*concentrationRate κ))
  let AU := amplitudeU p (κ*p) L/(κ*p)
  let AV := amplitudeV p (κ*p) L/p
  let U := physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
  let V := physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
  let FU := fun y : Plane => AU*logTailRemainder a.u (massA a) (tailC a) (‖y-ξ‖/δ)
  let FV := fun y : Plane => AV*logTailRemainder a.v (massB a) (tailD a) (‖y-ξ‖/δ)
  have hs := hshift p κ t hp₃ hκ ht
  have hp0 : 0 < p := by linarith
  have hxne : x ≠ ξ := sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le hdx))
  obtain ⟨hFU,hFV,hFj⟩ := (hrem p κ _ ell hp₀ hκ hs hell).2.2.2 a ξ x hdx hxR
  have hUD := dilation_remainder_value_bound (α:=DiskRadialFamily.scalingAlpha p (κ*p))
    hp0.le (hxR.trans (le_abs_self R)) hxne (hFU.differentiableAt (by norm_num))
    (physical_cell_log_decomposition_nhds a.u _ (κ*p) (massA a) (tailC a) L ξ x hxne)
  have hVD := dilation_remainder_value_bound (α:=DiskRadialFamily.scalingBeta p (κ*p))
    hp0.le (hxR.trans (le_abs_self R)) hxne (hFV.differentiableAt (by norm_num))
    (physical_cell_log_decomposition_nhds a.v _ p (massB a) (tailD a) L ξ x hxne)
  rw [abs_of_pos hα.1] at hUD
  rw [abs_of_pos hα.2.1] at hVD
  have hUV : |U x|+|V x| ≤ C₁/p := hv hp hq t ell ht hell ξ x hdx hxR
  have hF1 : ‖fderiv ℝ FU x‖+‖fderiv ℝ FV x‖ ≤ C₀*ε^(m-2)/p := by
    simpa only [norm_iteratedFDeriv_one] using hFj 1 (by omega)
  have heps : ε^(m-2) ≤ D/p := exponential_power_inverse_bound hp0 hlow
    (concentrationRate_compact_bounds hk₀ hκ).2.1 (by linarith)
  have hcoeff : DiskRadialFamily.scalingAlpha p (κ*p)*|U x|+
      DiskRadialFamily.scalingBeta p (κ*p)*|V x| ≤ (C₂/p)*(C₁/p) := by
    calc
      _ ≤ (C₂/p)*(|U x|+|V x|) := by
        nlinarith [mul_le_mul_of_nonneg_right hα.2.2.1 (abs_nonneg (U x)),
          mul_le_mul_of_nonneg_right hα.2.2.2 (abs_nonneg (V x))]
      _ ≤ _ := mul_le_mul_of_nonneg_left hUV (div_pos hC₂ hp0).le
  have hf : ‖fderiv ℝ FU x‖+‖fderiv ℝ FV x‖ ≤ C₀*D/p^2 := by
    calc
      _ ≤ C₀*ε^(m-2)/p := hF1
      _ ≤ C₀*(D/p)/p := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left heps hC₀.le) hp0.le
      _ = _ := by ring
  change |p*(DiskRadialFamily.scalingAlpha p (κ*p)*U x+fderiv ℝ U x (x-ξ))+p*AU*massA a|+
    |p*(DiskRadialFamily.scalingBeta p (κ*p)*V x+fderiv ℝ V x (x-ξ))+p*AV*massB a| ≤ C/p
  have hUD' : |p*(DiskRadialFamily.scalingAlpha p (κ*p)*U x+fderiv ℝ U x (x-ξ))+p*AU*massA a| ≤
      p*(DiskRadialFamily.scalingAlpha p (κ*p)*|U x|+|R| * ‖fderiv ℝ FU x‖) := by
    simpa only [mul_assoc] using hUD
  have hVD' : |p*(DiskRadialFamily.scalingBeta p (κ*p)*V x+fderiv ℝ V x (x-ξ))+p*AV*massB a| ≤
      p*(DiskRadialFamily.scalingBeta p (κ*p)*|V x|+|R| * ‖fderiv ℝ FV x‖) := by
    simpa only [mul_assoc] using hVD
  calc
    _ ≤ p*((C₂/p)*(C₁/p)+(|R|+1)*(C₀*D/p^2)) := by
      have hh : |R| * (‖fderiv ℝ FU x‖+‖fderiv ℝ FV x‖) ≤ (|R|+1)*(C₀*D/p^2) :=
        (mul_le_mul_of_nonneg_right (show |R| ≤ |R|+1 by linarith)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_left hf (by positivity))
      calc
        _ ≤ p*(DiskRadialFamily.scalingAlpha p (κ*p)*|U x|+
            DiskRadialFamily.scalingBeta p (κ*p)*|V x|+
            |R| * (‖fderiv ℝ FU x‖+‖fderiv ℝ FV x‖)) := by
          calc
            _ ≤ p*(DiskRadialFamily.scalingAlpha p (κ*p)*|U x|+|R| * ‖fderiv ℝ FU x‖)+
                p*(DiskRadialFamily.scalingBeta p (κ*p)*|V x|+|R| * ‖fderiv ℝ FV x‖) :=
              add_le_add hUD' hVD'
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hcoeff hh) hp0.le
    _ = C/p := by dsimp [C]; field_simp

end RadialPower.ProjectedLinear
