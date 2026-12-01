import LinearMatchedTailConstants
import LinearPhysicalTailDecomposition
import LinearTranslationAnnulus
import ResidualExteriorCoefficients

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open ProjectionCell ProjectionTail ProjectionSpatial LinearInverse Matching Geometric
local notation "Plane" => RadialLaplacian.Plane

/-- Actual physical cell values are O(1/p) on fixed annuli, uniformly for
every bounded matching offset and shifted actual radial profile. -/
theorem actual_matched_cells_annulus_values {k₀ k₁ m l u d R E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,P ≤ p → κ∈Icc k₀ k₁ →
      2 < p ∧ 2 < κ*p ∧ ∀ hp : 1 < p,∀ hq : 1 < κ*p,∀ t ell : ℝ,
      |t| ≤ E → |ell| ≤ E → ∀ ξ x : Plane,d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
      let a := matchedProfile p κ t hp hq
      let L := p*concentrationRate κ+ell
      let δ := Real.exp (-L)
      |physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u x|+
      |physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v x| ≤ C/p := by
  obtain ⟨P₀,C₀,hP₀,hC₀,hrem⟩ := actual_physical_remainder_four_jets (R:=R) hJ hk₀ hk hm hd hE
  obtain ⟨P₁,C₁,hP₁,hC₁,hconst⟩ := uniform_matched_physical_tail_constants hJ hk₀ hk hE
  obtain ⟨P₂,D,F,hP₂,_hD,hF,hamp⟩ := actual_amplitudes_uniform_prefactors hk₀ hk
    (show (0:ℝ) ≤ 1/2 by norm_num) hE
  obtain ⟨P₃,M,hP₃,hM,hmass⟩ := uniform_mass_and_slope hJ hk₀ hm
  obtain ⟨P₄,hP₄,hshift⟩ := hJ.uniform_shift hk₀ hk hE
  obtain ⟨K,hK,hlog⟩ := translated_log_jets_on_annulus (R:=R) hd
  let C := F*C₁+F*M*K+C₀
  have hK0 : 0 < K := by linarith
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨max P₀ (max P₁ (max P₂ (max P₃ P₄))),C,
    hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ
  have hp₀ := (le_max_left P₀ (max P₁ (max P₂ (max P₃ P₄)))).trans hpP
  have hpRest := (le_max_right P₀ (max P₁ (max P₂ (max P₃ P₄)))).trans hpP
  have hp₁ := (le_max_left P₁ (max P₂ (max P₃ P₄))).trans hpRest
  have hpRest₂ := (le_max_right P₁ (max P₂ (max P₃ P₄))).trans hpRest
  have hp₂ := (le_max_left P₂ (max P₃ P₄)).trans hpRest₂
  have hpRest₃ := (le_max_right P₂ (max P₃ P₄)).trans hpRest₂
  have hp₃ := (le_max_left P₃ P₄).trans hpRest₃
  have hp₄ := (le_max_right P₃ P₄).trans hpRest₃
  have hs0 := hshift p κ 0 hp₄ hκ (by simpa using hE)
  obtain ⟨hp2,hq2,_,_⟩ := hrem p κ _ 0 hp₀ hκ hs0 (by simpa using hE)
  refine ⟨hp2,hq2,?_⟩
  intro hp hq t ell ht hell ξ x hdx hxR
  dsimp only
  let a := matchedProfile p κ t hp hq
  let L := p*concentrationRate κ+ell
  let δ := Real.exp (-L)
  let ε := Real.exp (-(p*concentrationRate κ))
  let AU := amplitudeU p (κ*p) L/(κ*p)
  let AV := amplitudeV p (κ*p) L/p
  let FU := fun y : Plane => AU*logTailRemainder a.u (massA a) (tailC a) (‖y-ξ‖/δ)
  let FV := fun y : Plane => AV*logTailRemainder a.v (massB a) (tailD a) (‖y-ξ‖/δ)
  have hs := hshift p κ t hp₄ hκ ht
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < κ*p := by linarith
  have hxne : x ≠ ξ := sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le hdx))
  obtain ⟨_,_,ha0,hb0,_,_,haF,hbF⟩ := hamp p κ (concentrationRate κ) ell hp₂ hκ
    (concentrationRate_compact_bounds hk₀ hκ).2.2 hell
  have hAU : 0 ≤ AU := (div_pos ha0 hq0).le
  have hAV : 0 ≤ AV := (div_pos hb0 hp0).le
  have hc := (hconst p κ hp₁ hκ).2.2 hp hq t ell ht hell
  obtain ⟨hma,hmb,hmab,_⟩ := (hmass p κ _ hp₃ hκ hs).2.2.2 a
  have hl : |Real.log ‖x-ξ‖| ≤ K := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (hlog ξ x hdx hxR).2 0 (by omega)
  have hr := ((hrem p κ _ ell hp₀ hκ hs hell).2.2.2 a ξ x hdx hxR).2.2 0 (by omega)
  have hremv : |FU x|+|FV x| ≤ C₀/p := by
    have he : ε^(m-2) ≤ 1 := Residual.concentration_error_factor_le_one hp0
      (hk₀.trans_le hκ.1) (by linarith)
    have hrr : |FU x|+|FV x| ≤ C₀*ε^(m-2)/p := by
      simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hr
    exact hrr.trans (div_le_div_of_nonneg_right (by nlinarith) hp0.le)
  have helper (AU q b c U F : ℝ) (hAU : 0 ≤ AU)
      (he : U=AU*(q+c-b*L)-(AU*b)*Real.log ‖x-ξ‖+F) :
      |U| ≤ AU*|q+c-b*L|+AU*|b| *|Real.log ‖x-ξ‖|+|F| := by
    rw [he]
    apply (abs_add_le _ _).trans
    apply add_le_add _ le_rfl
    simpa only [abs_mul,abs_of_nonneg hAU] using abs_sub (AU*(q+c-b*L)) ((AU*b)*Real.log ‖x-ξ‖)
  have hU := helper AU (κ*p) (massA a) (tailC a) _ (FU x) hAU
    (physical_cell_log_decomposition a.u _ (κ*p) (massA a) (tailC a) L ξ x hxne)
  have hV := helper AV p (massB a) (tailD a) _ (FV x) hAV
    (physical_cell_log_decomposition a.v _ p (massB a) (tailD a) L ξ x hxne)
  have hconsts : AU*|κ*p+tailC a-massA a*L|+AV*|p+tailD a-massB a*L| ≤ (F/p)*C₁ := by
    have hu := mul_le_mul_of_nonneg_right haF (abs_nonneg (κ*p+tailC a-massA a*L))
    have hv := mul_le_mul_of_nonneg_right hbF (abs_nonneg (p+tailD a-massB a*L))
    have htotal := mul_le_mul_of_nonneg_left hc (div_pos hF hp0).le
    nlinarith only [hu,hv,htotal]
  have hlogs : (AU*|massA a|+AV*|massB a|)*|Real.log ‖x-ξ‖| ≤ (F/p)*M*K := by
    rw [abs_of_nonneg hma,abs_of_nonneg hmb]
    have hu := mul_le_mul_of_nonneg_right haF hma
    have hv := mul_le_mul_of_nonneg_right hbF hmb
    have hh := mul_le_mul_of_nonneg_left hmab (div_pos hF hp0).le
    have hpair : AU*massA a+AV*massB a ≤ (F/p)*M := by nlinarith only [hu,hv,hh]
    exact mul_le_mul hpair hl (abs_nonneg _) (by positivity)
  calc
    _ ≤ (F/p)*C₁+(F/p)*M*K+C₀/p := by nlinarith only [hU,hV,hconsts,hlogs,hremv]
    _ = C/p := by dsimp [C]; ring

end RadialPower.ProjectedLinear
