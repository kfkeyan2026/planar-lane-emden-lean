import DiskRadialFamilySource

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

def clippedData (p q s : ℝ) (hp : 1 < p) (hq : 1 < q) :
    RadialNonnegative.SourceData where
  F := fun z => positivePower p (min (1+z) 1)
  G := fun z => positivePower q (min z s)
  continuousF := (positivePower_continuous (lt_trans zero_lt_one hp)).comp
    ((continuous_const.add continuous_id).min continuous_const)
  continuousG := (positivePower_continuous (lt_trans zero_lt_one hq)).comp
    (continuous_id.min continuous_const)
  nonnegF := fun z => positivePower_nonneg _ _
  nonnegG := fun z => positivePower_nonneg _ _
  L := sourceLipschitzConstant p 1 hp+sourceLipschitzConstant q s hq
  nonnegL := add_nonneg (sourceLipschitzConstant_spec p 1 hp).1
    (sourceLipschitzConstant_spec q s hq).1
  lipschitzF := by
    intro x y
    have hh := positivePower_clipped_lipschitz hp 1 (1+x) (1+y)
    rw [show (1+x)-(1+y)=x-y by ring] at hh
    nlinarith [mul_nonneg (sourceLipschitzConstant_spec q s hq).1 (abs_nonneg (x-y))]
  lipschitzG := by
    intro x y
    have hh := positivePower_clipped_lipschitz hq s x y
    nlinarith [mul_nonneg (sourceLipschitzConstant_spec p 1 hp).1 (abs_nonneg (x-y))]

/-- The actual positive-part shooting IVP, with central values s and one. -/
structure Solution (p q s : ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ℝ → ℝ
  dv : ℝ → ℝ
  equation_u : RegularEquation u du (fun r => -positivePower p (v r))
  equation_v : RegularEquation v dv (fun r => -positivePower q (u r))
  initial_u : u 0 = s
  initial_v : v 0 = 1
  initial_du : du 0 = 0
  initial_dv : dv 0 = 0

theorem Solution.central_bounds {p q s : ℝ} (sol : Solution p q s) :
    ∀ r ≥ 0, sol.u r ≤ s ∧ sol.v r ≤ 1 := by
  have hu := sol.equation_u.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using positivePower_nonneg p (sol.v r))
  have hv := sol.equation_v.neg.monotone_of_source_nonneg
    (fun r _ => by simpa only [neg_neg] using positivePower_nonneg q (sol.u r))
  intro r hr
  have hU := hu (show (0:ℝ)∈Ici 0 by simp) hr hr
  have hV := hv (show (0:ℝ)∈Ici 0 by simp) hr hr
  change -sol.u 0 ≤ -sol.u r at hU
  change -sol.v 0 ≤ -sol.v r at hV
  rw [sol.initial_u] at hU
  rw [sol.initial_v] at hV
  constructor <;> linarith

def globalSolution (p q s : ℝ) (hp : 1 < p) (hq : 1 < q) : Solution p q s := by
  let sol := RadialNonnegative.globalSolution (clippedData p q s hp hq) s
  refine { u := sol.u
           v := fun r => 1+sol.v r
           du := sol.du
           dv := sol.dv
           equation_u := ?_
           equation_v := ?_
           initial_u := sol.initial_u
           initial_v := by rw [sol.initial_v]; ring
           initial_du := sol.initial_du
           initial_dv := sol.initial_dv }
  · apply sol.equation_u.congr_source
    intro r hr
    change -positivePower p (1+sol.v r) = -positivePower p (min (1+sol.v r) 1)
    rw [min_eq_left (by linarith [(sol.central_bounds r hr).2])]
  · apply (sol.equation_v.const_add 1).congr_source
    intro r hr
    change -positivePower q (sol.u r) = -positivePower q (min (sol.u r) s)
    rw [min_eq_left (sol.central_bounds r hr).1]

def Solution.asClipped {p q s : ℝ} (sol : Solution p q s)
    (hp : 1 < p) (hq : 1 < q) :
    RadialNonnegative.Solution (clippedData p q s hp hq) s where
  u := sol.u
  v := fun r => -1+sol.v r
  du := sol.du
  dv := sol.dv
  equation_u := sol.equation_u.congr_source (by
    intro r hr
    change -positivePower p (min (1+(-1+sol.v r)) 1) = -positivePower p (sol.v r)
    rw [show 1+(-1+sol.v r)=sol.v r by ring,min_eq_left (sol.central_bounds r hr).2])
  equation_v := (sol.equation_v.const_add (-1)).congr_source (by
    intro r hr
    change -positivePower q (min (sol.u r) s) = -positivePower q (sol.u r)
    rw [min_eq_left (sol.central_bounds r hr).1])
  initial_u := sol.initial_u
  initial_v := by rw [sol.initial_v]; ring
  initial_du := sol.initial_du
  initial_dv := sol.initial_dv

theorem solution_unique {p q s : ℝ} (hp : 1 < p) (hq : 1 < q)
    (a b : Solution p q s) : ∀ r ≥ 0, a.u r=b.u r ∧ a.v r=b.v r := by
  intro r hr
  have hh := RadialNonnegative.solution_unique (a.asClipped hp hq) (b.asClipped hp hq) r hr
  change a.u r=b.u r ∧ -1+a.v r = -1+b.v r at hh
  exact ⟨hh.1,by linarith [hh.2]⟩

theorem global_existence_uniqueness {p q s : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ∃ sol : Solution p q s, ∀ other : Solution p q s,
      ∀ r ≥ 0, sol.u r=other.u r ∧ sol.v r=other.v r :=
  ⟨globalSolution p q s hp hq,fun other => solution_unique hp hq _ other⟩

end DiskRadialFamily
#print axioms DiskRadialFamily.globalSolution
#print axioms DiskRadialFamily.solution_unique
#print axioms DiskRadialFamily.global_existence_uniqueness
