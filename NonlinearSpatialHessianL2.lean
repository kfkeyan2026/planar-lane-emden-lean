import NonlinearSpatialHessianNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace RadialPower.Residual.Spatial
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual nonlinear Hessian is in L2, with a quantitative estimate
from the correction's genuine H2 size and C1 smallness. The target
Hessian integrability is derived, not supplied as a regularity premise. -/
theorem nonlinear_increment_hessian_L2
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {F : ℝ→ℝ} {u w : E→ℝ} (hF : ContDiff ℝ 3 F)
    (hu : ContDiffOn ℝ 2 u Ω) (hw : ContDiffOn ℝ 2 w Ω)
    {K M a : ℝ} (hK : 0≤K) (hM : 0≤M) (ha : 0≤a) (ha1 : a≤1)
    (hbase : ∀x∈Ω,‖fderiv ℝ u x‖≤M ∧ ‖iteratedFDeriv ℝ 2 u x‖≤M)
    (hsmall : ∀x∈Ω,|w x|≤a ∧ ‖fderiv ℝ w x‖≤a)
    (hscalar : ∀x∈Ω,
      |deriv F (u x+w x)|≤K ∧
      (∀t:ℝ,|t|≤1 → |deriv (deriv F) (u x+t)|≤K) ∧
      (∀t:ℝ,|t|≤1 → |deriv (deriv (deriv F)) (u x+t)|≤K))
    (hH : MemLp (fun x => iteratedFDeriv ℝ 2 w x) 2 (volume.restrict Ω)) :
    MemLp (fun x => iteratedFDeriv ℝ 2 (fun y => F (u y+w y)-F (u y)) x)
      2 (volume.restrict Ω) ∧
    lpNorm (fun x => iteratedFDeriv ℝ 2 (fun y => F (u y+w y)-F (u y)) x)
      2 (volume.restrict Ω) ≤
      K*(lpNorm (fun x => iteratedFDeriv ℝ 2 w x) 2 (volume.restrict Ω)+
        (a*(M^2+3*M+1))*(volume Ω).toReal^(1/2:ℝ)) := by
  let μ := volume.restrict Ω
  let N := fun y => F (u y+w y)-F (u y)
  let c := a*(M^2+3*M+1)
  have hc : 0≤c := by dsimp [c]; positivity
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hN : ContDiffOn ℝ 2 N Ω :=
    ((hF.of_le (by norm_num)).comp_contDiffOn (hu.add hw)).sub
      ((hF.of_le (by norm_num)).comp_contDiffOn hu)
  have hNm : AEStronglyMeasurable (fun x => iteratedFDeriv ℝ 2 N x) μ := by
    have hcont : ContinuousOn (fun x => iteratedFDeriv ℝ 2 N x) Ω := by
      intro x hx
      exact (((hN x hx).contDiffAt (hΩ.mem_nhds hx)).continuousAt_iteratedFDeriv
        (by norm_num)).continuousWithinAt
    exact hcont.aestronglyMeasurable hΩ.measurableSet
  have hpoint : ∀ᵐx ∂μ,‖iteratedFDeriv ℝ 2 N x‖≤
      K*(‖iteratedFDeriv ℝ 2 w x‖+c) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    obtain ⟨hb1,hb2⟩ := hbase x hx
    obtain ⟨hw0,hw1⟩ := hsmall x hx
    obtain ⟨h₁,h₂,h₃⟩ := hscalar x hx
    have h := scalar_composition_second_increment_norm x hF
      ((hu x hx).contDiffAt (hΩ.mem_nhds hx))
      ((hw x hx).contDiffAt (hΩ.mem_nhds hx))
      zero_le_one hK hK hK h₁ h₂ h₃ (hw0.trans ha1)
    refine h.trans ?_
    calc
      _ ≤ K*‖iteratedFDeriv ℝ 2 w x‖+K*a*M+
          K*(2*M*a+a^2)+K*a*M^2 := by gcongr
      _ ≤ K*(‖iteratedFDeriv ℝ 2 w x‖+c) := by
        dsimp [c]
        have hs : a^2≤a := by nlinarith
        nlinarith only [mul_le_mul_of_nonneg_left hs hK]
  have hinner : MemLp (fun x => ‖iteratedFDeriv ℝ 2 w x‖+c) 2 μ :=
    hH.norm.add (memLp_const c)
  have hmaj : MemLp (fun x => K*(‖iteratedFDeriv ℝ 2 w x‖+c)) 2 μ :=
    hinner.const_mul K
  refine ⟨hmaj.mono' hNm hpoint,?_⟩
  have hmono : lpNorm (fun x => iteratedFDeriv ℝ 2 N x) 2 μ ≤
      lpNorm (fun x => K*(‖iteratedFDeriv ℝ 2 w x‖+c)) 2 μ := by
    rw [←toReal_eLpNorm hNm,←toReal_eLpNorm hmaj.aestronglyMeasurable]
    exact ENNReal.toReal_mono hmaj.eLpNorm_ne_top (eLpNorm_mono_ae_real hpoint)
  refine hmono.trans ?_
  calc
    _ = K*lpNorm (fun x => ‖iteratedFDeriv ℝ 2 w x‖+c) 2 μ := by
      simpa only [Pi.smul_def,smul_eq_mul,Real.nnnorm_of_nonneg hK,NNReal.coe_mk] using
        lpNorm_const_smul K (fun x => ‖iteratedFDeriv ℝ 2 w x‖+c) μ (p := 2)
    _ ≤ K*(lpNorm (fun x => ‖iteratedFDeriv ℝ 2 w x‖) 2 μ+
        lpNorm (fun _ : E => c) 2 μ) :=
      mul_le_mul_of_nonneg_left (lpNorm_add_le hH.norm (by norm_num)) hK
    _ = _ := by
      rw [lpNorm_norm hH.aestronglyMeasurable,lpNorm_const' (by norm_num) (by norm_num)]
      simp only [Real.norm_eq_abs,abs_of_nonneg hc,ENNReal.toReal_ofNat]
      simp only [μ,c,Measure.real,Measure.restrict_apply_univ,one_div]

end RadialPower.Residual.Spatial
