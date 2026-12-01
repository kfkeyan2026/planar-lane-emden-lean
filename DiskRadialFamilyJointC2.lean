import DiskRadialFamilyJointValues

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

def JointEstimateData.jetSourceConstant {p q s : ℝ} {hp : 1 < p} {hq : 1 < q}
    (d : JointEstimateData p q s hp hq) (R : ℝ) : ℝ :=
  d.Lp+d.Lq+d.sourceConstant*d.valueConstant R

def JointEstimateData.c2Constant {p q s : ℝ} {hp : 1 < p} {hq : 1 < q}
    (d : JointEstimateData p q s hp hq) (R : ℝ) : ℝ :=
  d.valueConstant R+(R+5)*d.jetSourceConstant R

def pairC2Distance {p q s m n t : ℝ} (a : Solution p q s) (b : Solution m n t)
    (x : RadialLaplacian.Plane) : ℝ :=
  |b.u ‖x‖-a.u ‖x‖|+|b.v ‖x‖-a.v ‖x‖| +
    ‖fderiv ℝ (fun y : RadialLaplacian.Plane => b.u ‖y‖) x-
      fderiv ℝ (fun y : RadialLaplacian.Plane => a.u ‖y‖) x‖ +
    ‖fderiv ℝ (fun y : RadialLaplacian.Plane => b.v ‖y‖) x-
      fderiv ℝ (fun y : RadialLaplacian.Plane => a.v ‖y‖) x‖ +
    ‖fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.u ‖y‖)) x-
      fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => a.u ‖y‖)) x‖ +
    ‖fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => b.v ‖y‖)) x-
      fderiv ℝ (fderiv ℝ (fun y : RadialLaplacian.Plane => a.v ‖y‖)) x‖

theorem JointEstimateData.jet_constants_nonneg {p q s R : ℝ} {hp : 1 < p} {hq : 1 < q}
    (d : JointEstimateData p q s hp hq) (hR : 0 ≤ R) :
    0 ≤ d.jetSourceConstant R ∧ 0 < d.c2Constant R := by
  have hJ : 0 ≤ d.jetSourceConstant R := add_nonneg (add_nonneg d.nonnegLp d.nonnegLq)
    (mul_nonneg d.sourceConstant_nonneg (d.valueConstant_pos R).le)
  refine ⟨hJ,?_⟩
  dsimp [c2Constant]
  exact add_pos_of_pos_of_nonneg (d.valueConstant_pos R) (mul_nonneg (by linarith) hJ)

theorem JointEstimateData.uniform_source_bound {p q s m n t R : ℝ}
    {hp : 1 < p} {hq : 1 < q} (d : JointEstimateData p q s hp hq)
    (a : Solution p q s) (b : Solution m n t)
    (hm : m ∈ Icc (p/2) (p+1)) (hn : n ∈ Icc (q/2) (q+1)) (ht : t ≤ s+1)
    (hR : 0 ≤ R) : ∀ r ∈ Icc 0 R,
    |(-positivePower m (b.v r))-(-positivePower p (a.v r))|+
    |(-positivePower n (b.u r))-(-positivePower q (a.u r))| ≤
      d.jetSourceConstant R*parameterDistance p q s m n t := by
  intro r hr
  have hs := d.source_pair_bound a b hm hn ht hr.1
  have hv := d.uniform_value_bound a b hm hn ht hR r hr
  have hmC := mul_le_mul_of_nonneg_left hv d.sourceConstant_nonneg
  dsimp [jetSourceConstant,parameterDistance] at *
  nlinarith [mul_nonneg d.nonnegLp (abs_nonneg (n-q)),mul_nonneg d.nonnegLp (abs_nonneg (t-s)),
    mul_nonneg d.nonnegLq (abs_nonneg (m-p)),mul_nonneg d.nonnegLq (abs_nonneg (t-s))]

theorem JointEstimateData.uniform_C2_bound {p q s m n t R : ℝ}
    {hp : 1 < p} {hq : 1 < q} (d : JointEstimateData p q s hp hq)
    (a : Solution p q s) (b : Solution m n t) (hm1 : 1 < m) (hn1 : 1 < n)
    (hm : m ∈ Icc (p/2) (p+1)) (hn : n ∈ Icc (q/2) (q+1)) (ht : t ≤ s+1)
    (hR : 0 ≤ R) : ∀ x : RadialLaplacian.Plane, ‖x‖ ≤ R →
      pairC2Distance a b x ≤ d.c2Constant R*parameterDistance p q s m n t := by
  let H := d.jetSourceConstant R*parameterDistance p q s m n t
  have hH : 0 ≤ H := mul_nonneg (d.jet_constants_nonneg hR).1 (by unfold parameterDistance; positivity)
  have hU : ∀ r ∈ Icc 0 R, |(-positivePower m (b.v r))-(-positivePower p (a.v r))| ≤ H := by
    intro r hr
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (d.uniform_source_bound a b hm hn ht hR r hr)
  have hV : ∀ r ∈ Icc 0 R, |(-positivePower n (b.u r))-(-positivePower q (a.u r))| ≤ H := by
    intro r hr
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (d.uniform_source_bound a b hm hn ht hR r hr)
  intro x hx
  have hv := d.uniform_value_bound a b hm hn ht hR ‖x‖ ⟨norm_nonneg _,hx⟩
  have hdu := b.equation_u.planar_gradient_difference_bound a.equation_u b.initial_du a.initial_du hR hU hx
  have hdv := b.equation_v.planar_gradient_difference_bound a.equation_v b.initial_dv a.initial_dv hR hV hx
  have hhu := b.equation_u.planar_hessian_difference_bound a.equation_u b.initial_du a.initial_du
    (b.source_quadratic_remainders hm1 hn1).1 (a.source_quadratic_remainders hp hq).1 hH hR hU hx
  have hhv := b.equation_v.planar_hessian_difference_bound a.equation_v b.initial_dv a.initial_dv
    (b.source_quadratic_remainders hm1 hn1).2 (a.source_quadratic_remainders hp hq).2 hH hR hV hx
  have hnorm := mul_le_mul_of_nonneg_left hx hH
  dsimp [pairC2Distance,c2Constant,H] at *
  nlinarith

/-- True local Lipschitz dependence of all planar derivatives up to order two
on both exponents and the shooting value, uniformly on each fixed ball. -/
theorem shooting_joint_C2_lipschitz {p q s R : ℝ} (hp : 1 < p) (hq : 1 < q)
    (a : Solution p q s) (hR : 0 ≤ R) :
    ∃ δ > 0, ∃ C > 0, ∀ m n t (b : Solution m n t), 1 < m → 1 < n →
      parameterDistance p q s m n t < δ →
      ∀ x : RadialLaplacian.Plane, ‖x‖ ≤ R → pairC2Distance a b x ≤ C*parameterDistance p q s m n t := by
  let d := jointEstimateData p q s hp hq
  let δ := min 1 (min (p/2) (q/2))
  have hδ : 0 < δ := by dsimp [δ]; exact lt_min zero_lt_one (lt_min (by linarith) (by linarith))
  refine ⟨δ,hδ,d.c2Constant R,(d.jet_constants_nonneg hR).2,?_⟩
  intro m n t b hm1 hn1 hnear
  have hmp : |m-p| < δ := by
    dsimp [parameterDistance] at hnear
    linarith [abs_nonneg (n-q),abs_nonneg (t-s)]
  have hnq : |n-q| < δ := by
    dsimp [parameterDistance] at hnear
    linarith [abs_nonneg (m-p),abs_nonneg (t-s)]
  have hts : |t-s| < δ := by
    dsimp [parameterDistance] at hnear
    linarith [abs_nonneg (m-p),abs_nonneg (n-q)]
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδp : δ ≤ p/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδq : δ ≤ q/2 := (min_le_right _ _).trans (min_le_right _ _)
  apply d.uniform_C2_bound a b hm1 hn1
  · constructor <;> linarith [(abs_lt.mp hmp).1,(abs_lt.mp hmp).2]
  · constructor <;> linarith [(abs_lt.mp hnq).1,(abs_lt.mp hnq).2]
  · linarith [(abs_lt.mp hts).2]
  · exact hR

end DiskRadialFamily
#print axioms DiskRadialFamily.JointEstimateData.uniform_source_bound
#print axioms DiskRadialFamily.JointEstimateData.uniform_C2_bound
#print axioms DiskRadialFamily.shooting_joint_C2_lipschitz

