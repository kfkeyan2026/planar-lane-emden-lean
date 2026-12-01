import DiskPrescribedHeightContinuity
import DiskCompactRatioOriginalStatement
import DiskBoundedPeakBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.DiskPrescribedHeight
open DiskRadialFamily RadialPower.DiskCompactRatio

private def reExponent {p q r : ℝ} (h : q=r) (S : Solution unitDisk p q) :
    Solution unitDisk p r := h ▸ S

@[simp] private theorem reExponent_v {p q r : ℝ} (h : q=r) (S : Solution unitDisk p q) :
    (reExponent h S).v=S.v := by cases h; rfl

/-- A uniform bound for the actual second peak, expressed with the literal
ratio q/p so it can be applied to any original solution. -/
theorem actual_compact_ratio_second_peak {k₀ k₁ ε : ℝ}
    (hk₀ : 0<k₀) (hk : k₀ ≤ k₁) (hε : 0<ε) :
    ∃ P>0,∀p q : ℝ,P ≤ p → q/p∈Icc k₀ k₁ → ∀S : Solution unitDisk p q,
      |S.v 0-Real.exp ((q/p)/(1+q/p))| ≤ ε := by
  obtain ⟨P,hP,hclose⟩ := original_disk_compact_ratio_uniform_limits hk₀ hk ε hε
  refine ⟨P,hP,?_⟩
  intro p q hp hκ S
  have hp0 : 0<p := hP.trans_le hp
  let κ := q/p
  have he : κ*p=q := div_mul_cancel₀ q hp0.ne'
  let T := reExponent he.symm S
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he1 : ‖e‖=1 := by simp [e]
  have hh := hclose p κ hp hκ T e he1
  have hv : |T.v 0-Real.exp (κ/(1+κ))| ≤ ε := by
    dsimp only [compactRatioError] at hh
    linarith [abs_nonneg (T.u 0-Real.exp (1/(1+κ))),
      abs_nonneg (p*PlanarRadial.radialMass (fun r=>(PlanarRadial.rayProfile T.v e r)^p) 1-
        RadialPower.Matching.radialB κ*Real.exp (1/(1+κ))),
      abs_nonneg (p*PlanarRadial.radialMass (fun r=>(PlanarRadial.rayProfile T.u e r)^(κ*p)) 1-
        RadialPower.Matching.radialB κ*Real.exp (κ/(1+κ)))]
  simpa only [T,reExponent_v,κ] using hv

/-- Every sufficiently large real p admits an exponent in the original
interval [p,exp(p^2)] with exactly prescribed H>=e. The right endpoint is
obtained from the true logarithmic lower bound, not a target height law. -/
theorem actual_prescribed_height_exists {H : ℝ} (hH : Real.exp 1 ≤ H) :
    ∃ P : ℝ,2 ≤ P ∧ ∀p : ℝ,P ≤ p →
      ∃q∈Icc p (Real.exp (p^2)),∀S : Solution unitDisk p q,S.v 0=H := by
  have hgap : 0<H-Real.exp (1/2:ℝ) := by
    have hh : Real.exp (1/2:ℝ)<Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  obtain ⟨P₀,hP₀,hclose⟩ := actual_compact_ratio_second_peak
    (k₀:=1) (k₁:=1) zero_lt_one le_rfl (half_pos hgap)
  obtain ⟨K,hK,hlower⟩ := DiskAllPath.actual_disk_log_peak_lower
  refine ⟨max P₀ (max 2 (K*H)),(le_max_left _ _).trans (le_max_right _ _),?_⟩
  intro p hpP
  have hpP₀ : P₀ ≤ p := (le_max_left _ _).trans hpP
  have hp2 : 2 ≤ p := ((le_max_left _ _).trans (le_max_right _ _)).trans hpP
  have hKH : K*H ≤ p := ((le_max_right _ _).trans (le_max_right _ _)).trans hpP
  have hp1 : 1<p := by linarith
  have hp0 : 0<p := by linarith
  have hpexp : p ≤ Real.exp (p^2) := by
    have hh := Real.add_one_le_exp (p^2)
    nlinarith
  have hq2 : 2 ≤ Real.exp (p^2) := hp2.trans hpexp
  have hq1 : 1<Real.exp (p^2) := hp1.trans_le hpexp
  apply actual_second_peak_intermediate hp1 hpexp
  · let S := selectedSolution ⟨(p,p),hp1,hp1⟩
    have hh := hclose p p hpP₀ (by simp only [div_self hp0.ne',mem_Icc,le_refl,and_self]) S
    have hpeak := secondPeak_eq_actual hp1 hp1 S
    rw [←hpeak,div_self hp0.ne'] at hh
    norm_num only at hh
    have hs := (le_abs_self (secondPeak p p-Real.exp (1/2:ℝ))).trans hh
    linarith
  · let S := selectedSolution ⟨(p,Real.exp (p^2)),hp1,hq1⟩
    have hh := hlower p (Real.exp (p^2)) hp2 hq2 S
    have hdiv : p^2/p=p := by field_simp
    rw [Real.log_exp,hdiv,←secondPeak_eq_actual hp1 hq1 S] at hh
    nlinarith

end PlanarPDE.DiskPrescribedHeight

