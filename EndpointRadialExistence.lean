import RadialNonnegativeProperties

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace EndpointRadial

def clippedData (tau : ℝ) (htau : 0 ≤ tau) : RadialNonnegative.SourceData where
  F := fun z => Real.exp (min z 0)
  G := fun z => tau*Real.exp (min z 0)
  continuousF := Real.continuous_exp.comp (continuous_id.min continuous_const)
  continuousG := continuous_const.mul
    (Real.continuous_exp.comp (continuous_id.min continuous_const))
  nonnegF := fun _ => (Real.exp_pos _).le
  nonnegG := fun _ => mul_nonneg htau (Real.exp_pos _).le
  L := 1+tau
  nonnegL := by positivity
  lipschitzF := by
    intro x y
    have hh := exp_min_lipschitz 0 x y
    simp only [Real.exp_zero,one_mul] at hh
    nlinarith [mul_nonneg htau (abs_nonneg (x-y))]
  lipschitzG := by
    intro x y
    rw [←mul_sub,abs_mul,abs_of_nonneg htau]
    have hh := exp_min_lipschitz 0 x y
    simp only [Real.exp_zero,one_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_left hh htau,abs_nonneg (x-y)]

structure Solution (tau : ℝ) where
  z : ℝ → ℝ
  w : ℝ → ℝ
  dz : ℝ → ℝ
  dw : ℝ → ℝ
  equation_z : RegularEquation z dz (fun r => -Real.exp (w r))
  equation_w : RegularEquation w dw (fun r => -(tau*Real.exp (z r)))
  initial_z : z 0=0
  initial_w : w 0=0
  initial_dz : dz 0=0
  initial_dw : dw 0=0

theorem Solution.central_bounds {tau : ℝ} (sol : Solution tau) (htau : 0 ≤ tau) :
    ∀ r ≥ 0, sol.z r ≤ 0 ∧ sol.w r ≤ 0 := by
  have hu := sol.equation_z.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using (Real.exp_pos (sol.w r)).le)
  have hv := sol.equation_w.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using mul_nonneg htau (Real.exp_pos (sol.z r)).le)
  intro r hr
  have hU := hu (show (0:ℝ)∈Ici 0 by simp) hr hr
  have hV := hv (show (0:ℝ)∈Ici 0 by simp) hr hr
  change -sol.z 0 ≤ -sol.z r at hU
  change -sol.w 0 ≤ -sol.w r at hV
  rw [sol.initial_z] at hU
  rw [sol.initial_w] at hV
  constructor <;> linarith

/-- An actual global construction, including the degenerate value tau=0. -/
def globalSolution (tau : ℝ) (htau : 0 ≤ tau) : Solution tau := by
  let sol := RadialNonnegative.globalSolution (clippedData tau htau) 0
  refine { z := sol.u
           w := sol.v
           dz := sol.du
           dw := sol.dv
           equation_z := ?_
           equation_w := ?_
           initial_z := sol.initial_u
           initial_w := sol.initial_v
           initial_dz := sol.initial_du
           initial_dw := sol.initial_dv }
  · apply sol.equation_u.congr_source
    intro r hr
    change -Real.exp (sol.v r) = -Real.exp (min (sol.v r) 0)
    rw [min_eq_left (sol.central_bounds r hr).2]
  · apply sol.equation_v.congr_source
    intro r hr
    change -(tau*Real.exp (sol.u r)) = -(tau*Real.exp (min (sol.u r) 0))
    rw [min_eq_left (sol.central_bounds r hr).1]

def Solution.asClipped {tau : ℝ} (sol : Solution tau) (htau : 0 ≤ tau) :
    RadialNonnegative.Solution (clippedData tau htau) 0 where
  u := sol.z
  v := sol.w
  du := sol.dz
  dv := sol.dw
  equation_u := sol.equation_z.congr_source (by
    intro r hr
    change -Real.exp (min (sol.w r) 0) = -Real.exp (sol.w r)
    rw [min_eq_left (sol.central_bounds htau r hr).2])
  equation_v := sol.equation_w.congr_source (by
    intro r hr
    change -(tau*Real.exp (min (sol.z r) 0)) = -(tau*Real.exp (sol.z r))
    rw [min_eq_left (sol.central_bounds htau r hr).1])
  initial_u := sol.initial_z
  initial_v := sol.initial_w
  initial_du := sol.initial_dz
  initial_dv := sol.initial_dw

theorem solution_unique {tau : ℝ} (htau : 0 ≤ tau) (a b : Solution tau) :
    ∀ r ≥ 0, a.z r=b.z r ∧ a.w r=b.w r :=
  RadialNonnegative.solution_unique (a.asClipped htau) (b.asClipped htau)

theorem global_existence_uniqueness {tau : ℝ} (htau : 0 ≤ tau) :
    ∃ sol : Solution tau, ∀ other : Solution tau,
      ∀ r ≥ 0, sol.z r=other.z r ∧ sol.w r=other.w r :=
  ⟨globalSolution tau htau,fun other => solution_unique htau _ other⟩

end EndpointRadial

#print axioms EndpointRadial.clippedData
#print axioms EndpointRadial.Solution.central_bounds
#print axioms EndpointRadial.globalSolution
#print axioms EndpointRadial.Solution.asClipped
#print axioms EndpointRadial.solution_unique
#print axioms EndpointRadial.global_existence_uniqueness
