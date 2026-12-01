import FinitePowerExistence
import EndpointRadialBounds

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower
open scoped Topology
namespace DiskEndpointInner

/-- The central finite-exponent system, including tau=0. -/
structure PowerSolution (p q τ : ℝ) where
  z : ℝ → ℝ
  w : ℝ → ℝ
  dz : ℝ → ℝ
  dw : ℝ → ℝ
  equation_z : RegularEquation z dz (fun r => -powerSource p (w r))
  equation_w : RegularEquation w dw (fun r => -(τ*powerSource q (z r)))
  initial_z : z 0 = 0
  initial_w : w 0 = 0
  initial_dz : dz 0 = 0
  initial_dw : dw 0 = 0

def clippedPowerData (p q τ : ℝ) (hp : 1 < p) (hq : 1 < q) (hτ : 0 ≤ τ) :
    RadialNonnegative.SourceData where
  F := fun z => powerSource p (min z 0)
  G := fun z => τ*powerSource q (min z 0)
  continuousF := (powerSource_continuous (zero_lt_one.trans hp)).comp (continuous_id.min continuous_const)
  continuousG := continuous_const.mul
    ((powerSource_continuous (zero_lt_one.trans hq)).comp (continuous_id.min continuous_const))
  nonnegF := fun _ => powerSource_nonneg _ _
  nonnegG := fun _ => mul_nonneg hτ (powerSource_nonneg _ _)
  L := sourceLipschitzConstant p 0 hp + τ*sourceLipschitzConstant q 0 hq
  nonnegL := add_nonneg (sourceLipschitzConstant_spec p 0 hp).1
    (mul_nonneg hτ (sourceLipschitzConstant_spec q 0 hq).1)
  lipschitzF := by
    intro x y
    have hh := (sourceLipschitzConstant_spec p 0 hp).2 x y
    nlinarith [mul_nonneg (mul_nonneg hτ (sourceLipschitzConstant_spec q 0 hq).1) (abs_nonneg (x-y))]
  lipschitzG := by
    intro x y
    rw [←mul_sub,abs_mul,abs_of_nonneg hτ]
    have hh := mul_le_mul_of_nonneg_left ((sourceLipschitzConstant_spec q 0 hq).2 x y) hτ
    nlinarith [mul_nonneg (sourceLipschitzConstant_spec p 0 hp).1 (abs_nonneg (x-y))]

theorem PowerSolution.central_bounds {p q τ : ℝ} (a : PowerSolution p q τ) (hτ : 0 ≤ τ) :
    ∀r≥0,a.z r ≤ 0 ∧ a.w r ≤ 0 := by
  have hu := a.equation_z.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using powerSource_nonneg p (a.w r))
  have hv := a.equation_w.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using mul_nonneg hτ (powerSource_nonneg q (a.z r)))
  intro r hr
  have hU := hu (show (0:ℝ)∈Ici 0 by simp) hr hr
  have hV := hv (show (0:ℝ)∈Ici 0 by simp) hr hr
  change -a.z 0 ≤ -a.z r at hU
  change -a.w 0 ≤ -a.w r at hV
  rw [a.initial_z] at hU
  rw [a.initial_w] at hV
  constructor <;> linarith

def globalPowerSolution (p q τ : ℝ) (hp : 1 < p) (hq : 1 < q) (hτ : 0 ≤ τ) :
    PowerSolution p q τ := by
  let a := RadialNonnegative.globalSolution (clippedPowerData p q τ hp hq hτ) 0
  refine { z := a.u
           w := a.v
           dz := a.du
           dw := a.dv
           equation_z := ?_
           equation_w := ?_
           initial_z := a.initial_u
           initial_w := a.initial_v
           initial_dz := a.initial_du
           initial_dw := a.initial_dv }
  · apply a.equation_u.congr_source
    intro r hr
    change -powerSource p (a.v r) = -powerSource p (min (a.v r) 0)
    rw [min_eq_left (a.central_bounds r hr).2]
  · apply a.equation_v.congr_source
    intro r hr
    change -(τ*powerSource q (a.u r)) = -(τ*powerSource q (min (a.u r) 0))
    rw [min_eq_left (a.central_bounds r hr).1]

def PowerSolution.asClipped {p q τ : ℝ} (a : PowerSolution p q τ)
    (hp : 1 < p) (hq : 1 < q) (hτ : 0 ≤ τ) :
    RadialNonnegative.Solution (clippedPowerData p q τ hp hq hτ) 0 where
  u := a.z
  v := a.w
  du := a.dz
  dv := a.dw
  equation_u := a.equation_z.congr_source (by
    intro r hr
    change -powerSource p (min (a.w r) 0) = -powerSource p (a.w r)
    rw [min_eq_left (a.central_bounds hτ r hr).2])
  equation_v := a.equation_w.congr_source (by
    intro r hr
    change -(τ*powerSource q (min (a.z r) 0)) = -(τ*powerSource q (a.z r))
    rw [min_eq_left (a.central_bounds hτ r hr).1])
  initial_u := a.initial_z
  initial_v := a.initial_w
  initial_du := a.initial_dz
  initial_dv := a.initial_dw

theorem power_solution_unique {p q τ : ℝ} (hp : 1 < p) (hq : 1 < q) (hτ : 0 ≤ τ)
    (a b : PowerSolution p q τ) : ∀r≥0,a.z r = b.z r ∧ a.w r = b.w r :=
  RadialNonnegative.solution_unique (a.asClipped hp hq hτ) (b.asClipped hp hq hτ)

theorem PowerSolution.quadratic_bounds {p q τ : ℝ} (a : PowerSolution p q τ)
    (hp : 0 < p) (hq : 0 < q) (hτ : 0 ≤ τ) {r : ℝ} (hr : 0 ≤ r) :
    -r^2/4 ≤ a.z r ∧ a.z r ≤ 0 ∧ -τ*r^2/4 ≤ a.w r ∧ a.w r ≤ 0 := by
  have hz := a.equation_z.neg.quadratic_upper (M:=1) (fun t ht => ?_) hr
  · have hw := a.equation_w.neg.quadratic_upper (M:=τ) (fun t ht => ?_) hr
    · change -a.z r ≤ -a.z 0+1*r^2/4 at hz
      change -a.w r ≤ -a.w 0+τ*r^2/4 at hw
      rw [a.initial_z] at hz
      rw [a.initial_w] at hw
      exact ⟨by linarith,(a.central_bounds hτ r hr).1,by linarith,(a.central_bounds hτ r hr).2⟩
    · simp only [neg_neg]
      have hh := (powerSource_le_exp hq (a.z t)).trans
        (Real.exp_le_one_iff.mpr (a.central_bounds hτ t ht).1)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hτ
  · simp only [neg_neg]
    exact (powerSource_le_exp hp (a.w t)).trans
      (Real.exp_le_one_iff.mpr (a.central_bounds hτ t ht).2)

end DiskEndpointInner
