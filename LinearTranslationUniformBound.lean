import LinearPhysicalTranslationIdentity
import ProjectionActualSlope
import ProjectionAmplitudeUniform
import ProjectionPhysicalRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set RadialShooting
namespace RadialPower.ProjectedLinear
open ProjectionCell ProjectionTail LinearInverse
local notation "Plane" => RadialLaplacian.Plane

/-- Centre source control and finite total mass together give a true global
bound for the planar first derivatives of every actual finite profile. -/
theorem actual_profiles_uniform_gradient {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hm : 2 < m) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
    P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
    1 < p ∧ 1 < κ*p ∧ ∀a : PowerSolution p (κ*p) s, ∀x : Plane,
      ‖fderiv ℝ (fun y : Plane => a.u ‖y‖) x‖ +
      ‖fderiv ℝ (fun y : Plane => a.v ‖y‖) x‖ ≤ C := by
  obtain ⟨P,D,hP,hD,hbound⟩ := uniform_mass_and_slope hJ hk₀ hm
  refine ⟨P,D+(1+Real.exp u)/2,hP,by positivity,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,_,hactual⟩ := hbound p κ s hp hκ hs
  refine ⟨hp1,hq1,?_⟩
  intro a x
  by_cases hx : ‖x‖ ≤ 1
  · have hc := finite_source_average_bound a (by linarith) (by linarith) (norm_nonneg x)
    rw [(a.equation_u.radial_hasFDerivAt_massAverage a.initial_du x).fderiv,
      (a.equation_v.radial_hasFDerivAt_massAverage a.initial_dv x).fderiv,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,innerSL_apply_norm]
    have hb := Real.exp_le_exp.mpr hs.2
    have hu := mul_le_mul hc.1 hx (norm_nonneg x) (by norm_num : (0:ℝ)≤1/2)
    have hv := mul_le_mul hc.2 hx (norm_nonneg x) (by positivity : (0:ℝ)≤Real.exp s/2)
    nlinarith
  · have hr : 0 < ‖x‖ := by linarith [norm_nonneg x]
    have hd := (hactual a).2.2.2 ‖x‖ hr
    have hu := radialDerivative_norm_le (E:=Plane) a.du x
    have hv := radialDerivative_norm_le (E:=Plane) a.dv x
    rw [(radial_hasFDerivAt a.equation_u.derivative a.initial_du x).fderiv,
      (radial_hasFDerivAt a.equation_v.derivative a.initial_dv x).fderiv]
    rw [a.equation_u.slope_eq_deriv hr.le] at hu
    rw [a.equation_v.slope_eq_deriv hr.le] at hv
    have hdiv : D/‖x‖ ≤ D := (div_le_iff₀ hr).mpr (by nlinarith)
    have hh := add_le_add hu hv
    exact hh.trans (hd.trans (hdiv.trans (by linarith [Real.exp_pos u])))
/-- The manuscript translations p*delta*D(cell) are uniformly bounded on
all of the plane, with the actual amplitude definitions. -/
theorem actual_physical_translations_uniform_bound {k₀ k₁ m l u E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hE : 0 ≤ E) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
    P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
    1 < p ∧ 1 < κ*p ∧ ∀ a : PowerSolution p (κ*p) s,
    ∀ ξ x e : Plane, ‖e‖ ≤ 1 →
    let L := p*concentrationRate κ+ell
    let δ := Real.exp (-L)
    |p*δ*fderiv ℝ (physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u) x e|+
    |p*δ*fderiv ℝ (physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v) x e| ≤ C := by
  obtain ⟨P₁,D,hP₁,hD,hgrad⟩ := actual_profiles_uniform_gradient hJ hk₀ hm
  obtain ⟨P₂,B,F,hP₂,hB,_hF,hamp⟩ :=
    actual_amplitudes_uniform_prefactors hk₀ hk (show (0:ℝ) ≤ 1/2 by norm_num) hE
  let H := B/k₀+B
  refine ⟨max P₁ P₂,H*D,hP₁.trans_le (le_max_left _ _),by dsimp [H]; positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp1,hq1,hg⟩ := hgrad p κ s ((le_max_left _ _).trans hp) hκ hs
  obtain ⟨_,_,hA,hV,hAB,hVB,_,_⟩ := hamp p κ (concentrationRate κ) ell
    ((le_max_right _ _).trans hp) hκ (concentrationRate_compact_bounds hk₀ hκ).2.2 hell
  refine ⟨hp1,hq1,?_⟩
  intro a ξ x e he
  dsimp only
  let δ := Real.exp (-(p*concentrationRate κ+ell))
  let y := δ⁻¹ • (x-ξ)
  have hd : 0 < δ := Real.exp_pos _
  have hy : ξ+δ • y=x := by
    dsimp [y]
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul,add_sub_cancel]
  have hpu := physical_translation_identity a.equation_u a.initial_du p
    (amplitudeU p (κ*p) (p*concentrationRate κ+ell)) (κ*p) hd ξ y e
  have hpv := physical_translation_identity a.equation_v a.initial_dv p
    (amplitudeV p (κ*p) (p*concentrationRate κ+ell)) p hd ξ y e
  rw [hy] at hpu hpv
  have hk0 : 0 < κ := hk₀.trans_le hκ.1
  have hp0 : 0 < p := by linarith
  have hcoef : p*amplitudeU p (κ*p) (p*concentrationRate κ+ell)/(κ*p) =
      amplitudeU p (κ*p) (p*concentrationRate κ+ell)/κ := by field_simp
  rw [hcoef] at hpu
  rw [mul_div_cancel_left₀ _ hp0.ne'] at hpv
  rw [hpu,hpv,abs_mul,abs_mul,abs_of_pos (div_pos hA hk0),abs_of_pos hV]
  have hUH : amplitudeU p (κ*p) (p*concentrationRate κ+ell)/κ ≤ H := by
    have hh := div_le_div_of_nonneg_left hA.le hk₀ hκ.1
    have hb := div_le_div_of_nonneg_right hAB hk₀.le
    dsimp [H]
    linarith
  have hVH : amplitudeV p (κ*p) (p*concentrationRate κ+ell) ≤ H := by
    dsimp [H]
    have hh : 0 ≤ B/k₀ := by positivity
    linarith
  have hUe : |fderiv ℝ (fun y : Plane => a.u ‖y‖) y e| ≤
      ‖fderiv ℝ (fun y : Plane => a.u ‖y‖) y‖ := by
    simpa only [Real.norm_eq_abs,mul_one] using
      ((fderiv ℝ (fun y : Plane => a.u ‖y‖) y).le_opNorm e).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  have hVe : |fderiv ℝ (fun y : Plane => a.v ‖y‖) y e| ≤
      ‖fderiv ℝ (fun y : Plane => a.v ‖y‖) y‖ := by
    simpa only [Real.norm_eq_abs,mul_one] using
      ((fderiv ℝ (fun y : Plane => a.v ‖y‖) y).le_opNorm e).trans
      (mul_le_mul_of_nonneg_left he (norm_nonneg _))
  calc
    _ ≤ H*‖fderiv ℝ (fun y : Plane => a.u ‖y‖) y‖+
        H*‖fderiv ℝ (fun y : Plane => a.v ‖y‖) y‖ :=
      add_le_add (mul_le_mul hUH hUe (abs_nonneg _) (by dsimp [H]; positivity))
        (mul_le_mul hVH hVe (abs_nonneg _) (by dsimp [H]; positivity))
    _ ≤ H*D := by nlinarith [hg a y,show 0 ≤ H by dsimp [H]; positivity]
end RadialPower.ProjectedLinear
#print axioms RadialPower.ProjectedLinear.actual_profiles_uniform_gradient


#print axioms RadialPower.ProjectedLinear.actual_physical_translations_uniform_bound
