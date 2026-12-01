import RadialNonnegativeProperties

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section

namespace RadialPower

def sourceLipschitzConstant (m A : ℝ) (hm : 1 < m) : ℝ :=
  (powerSource_clipped_lipschitz hm A).choose

theorem sourceLipschitzConstant_spec (m A : ℝ) (hm : 1 < m) :
    0 ≤ sourceLipschitzConstant m A hm ∧ ∀ x y,
      |powerSource m (min x A)-powerSource m (min y A)| ≤
        sourceLipschitzConstant m A hm*|x-y| :=
  (powerSource_clipped_lipschitz hm A).choose_spec

def clippedPowerData (p q s : ℝ) (hp : 1 < p) (hq : 1 < q) :
    RadialNonnegative.SourceData where
  F := fun z => powerSource p (min z 0)
  G := fun z => powerSource q (min z s)
  continuousF := (powerSource_continuous (lt_trans zero_lt_one hp)).comp
    (continuous_id.min continuous_const)
  continuousG := (powerSource_continuous (lt_trans zero_lt_one hq)).comp
    (continuous_id.min continuous_const)
  nonnegF := fun z => powerSource_nonneg _ _
  nonnegG := fun z => powerSource_nonneg _ _
  L := sourceLipschitzConstant p 0 hp+sourceLipschitzConstant q s hq
  nonnegL := add_nonneg (sourceLipschitzConstant_spec p 0 hp).1 (sourceLipschitzConstant_spec q s hq).1
  lipschitzF := by
    intro x y
    have hh := (sourceLipschitzConstant_spec p 0 hp).2 x y
    nlinarith [mul_nonneg (sourceLipschitzConstant_spec q s hq).1 (abs_nonneg (x-y))]
  lipschitzG := by
    intro x y
    have hh := (sourceLipschitzConstant_spec q s hq).2 x y
    nlinarith [mul_nonneg (sourceLipschitzConstant_spec p 0 hp).1 (abs_nonneg (x-y))]

structure PowerSolution (p q s : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  equation_u : RegularEquation u du (fun r => -powerSource p (v r))
  equation_v : RegularEquation v dv (fun r => -powerSource q (u r))
  initial_u : u 0 = s
  initial_v : v 0 = 0
  initial_du : du 0 = 0
  initial_dv : dv 0 = 0

theorem PowerSolution.central_bounds {p q s : ℝ} (sol : PowerSolution p q s) :
    ∀ r ≥ 0, sol.u r ≤ s ∧ sol.v r ≤ 0 := by
  have hu := sol.equation_u.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using powerSource_nonneg p (sol.v r))
  have hv := sol.equation_v.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using powerSource_nonneg q (sol.u r))
  intro r hr
  have hU := hu (show (0:ℝ)∈Ici 0 by simp) hr hr
  have hV := hv (show (0:ℝ)∈Ici 0 by simp) hr hr
  change -sol.u 0 ≤ -sol.u r at hU
  change -sol.v 0 ≤ -sol.v r at hV
  rw [sol.initial_u] at hU
  rw [sol.initial_v] at hV
  constructor <;> linarith

/-- The constructed globally Lipschitz system has nonpositive sources, so
its actual central upper bounds remove both artificial clips. -/
def globalPowerSolution (p q s : ℝ) (hp : 1 < p) (hq : 1 < q) : PowerSolution p q s := by
  let sol := RadialNonnegative.globalSolution (clippedPowerData p q s hp hq) s
  refine { u := sol.u
           v := sol.v
           du := sol.du
           dv := sol.dv
           equation_u := ?_
           equation_v := ?_
           initial_u := sol.initial_u
           initial_v := sol.initial_v
           initial_du := sol.initial_du
           initial_dv := sol.initial_dv }
  · apply sol.equation_u.congr_source
    intro r hr
    change -powerSource p (sol.v r) = -powerSource p (min (sol.v r) 0)
    rw [min_eq_left (sol.central_bounds r hr).2]
  · apply sol.equation_v.congr_source
    intro r hr
    change -powerSource q (sol.u r) = -powerSource q (min (sol.u r) s)
    rw [min_eq_left (sol.central_bounds r hr).1]

def PowerSolution.asClipped {p q s : ℝ} (sol : PowerSolution p q s)
    (hp : 1 < p) (hq : 1 < q) :
    RadialNonnegative.Solution (clippedPowerData p q s hp hq) s where
  u := sol.u
  v := sol.v
  du := sol.du
  dv := sol.dv
  equation_u := sol.equation_u.congr_source (by
    intro r hr
    change -powerSource p (min (sol.v r) 0) = -powerSource p (sol.v r)
    rw [min_eq_left (sol.central_bounds r hr).2])
  equation_v := sol.equation_v.congr_source (by
    intro r hr
    change -powerSource q (min (sol.u r) s) = -powerSource q (sol.u r)
    rw [min_eq_left (sol.central_bounds r hr).1])
  initial_u := sol.initial_u
  initial_v := sol.initial_v
  initial_du := sol.initial_du
  initial_dv := sol.initial_dv

theorem power_solution_unique {p q s : ℝ} (hp : 1 < p) (hq : 1 < q)
    (a b : PowerSolution p q s) : ∀ r ≥ 0, a.u r=b.u r ∧ a.v r=b.v r :=
  RadialNonnegative.solution_unique (a.asClipped hp hq) (b.asClipped hp hq)

theorem power_global_existence_uniqueness {p q s : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ sol : PowerSolution p q s, ∀ other : PowerSolution p q s,
      ∀ r ≥ 0, sol.u r=other.u r ∧ sol.v r=other.v r :=
  ⟨globalPowerSolution p q s hp hq,fun other => power_solution_unique hp hq _ other⟩

end RadialPower

#print axioms RadialPower.sourceLipschitzConstant_spec
#print axioms RadialPower.clippedPowerData
#print axioms RadialPower.PowerSolution.central_bounds
#print axioms RadialPower.globalPowerSolution
#print axioms RadialPower.PowerSolution.asClipped
#print axioms RadialPower.power_solution_unique
#print axioms RadialPower.power_global_existence_uniqueness
