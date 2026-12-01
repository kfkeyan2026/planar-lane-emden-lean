import DiskRadialFamilyExponentBounds
import RadialPlanarJetBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

structure JointEstimateData (p q s : ℝ) (hp : 1 < p) (hq : 1 < q) where
  Lp : ℝ
  Lq : ℝ
  nonnegLp : 0 ≤ Lp
  nonnegLq : 0 ≤ Lq
  boundP : ∀ m ∈ Icc (p/2) (p+1), ∀ x ≤ 1, ∀ y ≤ 1,
    |positivePower m x-positivePower p y| ≤ Lp*|m-p|+sourceLipschitzConstant p 1 hp*|x-y|
  boundQ : ∀ m ∈ Icc (q/2) (q+1), ∀ x ≤ s+1, ∀ y ≤ s+1,
    |positivePower m x-positivePower q y| ≤ Lq*|m-q|+sourceLipschitzConstant q (s+1) hq*|x-y|

def jointEstimateData (p q s : ℝ) (hp : 1 < p) (hq : 1 < q) : JointEstimateData p q s hp hq := by
  let a := positivePower_joint_bound hp 1
  let b := positivePower_joint_bound hq (s+1)
  exact ⟨a.choose,b.choose,a.choose_spec.1,b.choose_spec.1,a.choose_spec.2,b.choose_spec.2⟩

def parameterDistance (p q s m n t : ℝ) : ℝ := |m-p|+|n-q|+|t-s|

def JointEstimateData.sourceConstant {p q s : ℝ} {hp : 1 < p} {hq : 1 < q}
    (_d : JointEstimateData p q s hp hq) : ℝ :=
  sourceLipschitzConstant p 1 hp+sourceLipschitzConstant q (s+1) hq

def JointEstimateData.valueConstant {p q s : ℝ} {hp : 1 < p} {hq : 1 < q}
    (d : JointEstimateData p q s hp hq) (R : ℝ) : ℝ :=
  (1+R^2*(d.Lp+d.Lq))*Real.exp (d.sourceConstant*R^2)

theorem JointEstimateData.sourceConstant_nonneg {p q s : ℝ} {hp : 1 < p} {hq : 1 < q}
    (d : JointEstimateData p q s hp hq) : 0 ≤ d.sourceConstant :=
  add_nonneg (sourceLipschitzConstant_spec p 1 hp).1 (sourceLipschitzConstant_spec q (s+1) hq).1

theorem JointEstimateData.valueConstant_pos {p q s : ℝ} {hp : 1 < p} {hq : 1 < q}
    (d : JointEstimateData p q s hp hq) (R : ℝ) : 0 < d.valueConstant R := by
  unfold valueConstant
  have hh := add_nonneg d.nonnegLp d.nonnegLq
  positivity

theorem JointEstimateData.source_pair_bound {p q s m n t : ℝ} {hp : 1 < p} {hq : 1 < q}
    (d : JointEstimateData p q s hp hq) (a : Solution p q s) (b : Solution m n t)
    (hm : m ∈ Icc (p/2) (p+1)) (hn : n ∈ Icc (q/2) (q+1)) (ht : t ≤ s+1)
    {r : ℝ} (hr : 0 ≤ r) :
    |(-positivePower m (b.v r))-(-positivePower p (a.v r))|+
    |(-positivePower n (b.u r))-(-positivePower q (a.u r))| ≤
      d.sourceConstant*(|b.u r-a.u r|+|b.v r-a.v r|)+d.Lp*|m-p|+d.Lq*|n-q| := by
  have ha := a.central_bounds r hr
  have hb := b.central_bounds r hr
  have hP := d.boundP m hm (b.v r) hb.2 (a.v r) ha.2
  have hQ := d.boundQ n hn (b.u r) (hb.1.trans ht) (a.u r) (by linarith [ha.1])
  rw [neg_sub_neg,neg_sub_neg,abs_sub_comm (positivePower p (a.v r)),
    abs_sub_comm (positivePower q (a.u r))]
  dsimp [sourceConstant]
  nlinarith [mul_nonneg (sourceLipschitzConstant_spec p 1 hp).1 (abs_nonneg (b.u r-a.u r)),
    mul_nonneg (sourceLipschitzConstant_spec q (s+1) hq).1 (abs_nonneg (b.v r-a.v r))]

theorem JointEstimateData.uniform_value_bound {p q s m n t R : ℝ}
    {hp : 1 < p} {hq : 1 < q} (d : JointEstimateData p q s hp hq)
    (a : Solution p q s) (b : Solution m n t)
    (hm : m ∈ Icc (p/2) (p+1)) (hn : n ∈ Icc (q/2) (q+1)) (ht : t ≤ s+1)
    (hR : 0 ≤ R) : ∀ r ∈ Icc 0 R,
    |b.u r-a.u r|+|b.v r-a.v r| ≤ d.valueConstant R*parameterDistance p q s m n t := by
  let H := d.Lp*|m-p|+d.Lq*|n-q|
  let D := parameterDistance p q s m n t
  have hH : 0 ≤ H := add_nonneg (mul_nonneg d.nonnegLp (abs_nonneg _))
    (mul_nonneg d.nonnegLq (abs_nonneg _))
  have hD : 0 ≤ D := by dsimp [D,parameterDistance]; positivity
  have hL : 0 ≤ d.Lp+d.Lq := add_nonneg d.nonnegLp d.nonnegLq
  have hHD : H ≤ (d.Lp+d.Lq)*D := by
    dsimp [H,D,parameterDistance]
    nlinarith [mul_nonneg d.nonnegLp (abs_nonneg (n-q)),mul_nonneg d.nonnegLp (abs_nonneg (t-s)),
      mul_nonneg d.nonnegLq (abs_nonneg (m-p)),mul_nonneg d.nonnegLq (abs_nonneg (t-s))]
  have hsD : |t-s| ≤ D := by dsimp [D,parameterDistance]; linarith [abs_nonneg (m-p),abs_nonneg (n-q)]
  intro r hr
  have hh := pair_forcing_bound (b.equation_u.sub a.equation_u) (b.equation_v.sub a.equation_v)
    d.sourceConstant_nonneg hH hr.1 (by
      intro z hz
      have h := d.source_pair_bound a b hm hn ht hz.1
      dsimp [H]
      linarith)
  simp only [a.initial_u,b.initial_u,a.initial_v,b.initial_v,sub_self,abs_zero,add_zero] at hh
  have hsq : r^2 ≤ R^2 := (sq_le_sq₀ hr.1 hR).mpr hr.2
  have hmul : r^2*H ≤ R^2*((d.Lp+d.Lq)*D) :=
    (mul_le_mul_of_nonneg_right hsq hH).trans (mul_le_mul_of_nonneg_left hHD (sq_nonneg R))
  have hfirst : |t-s|+r^2*H ≤ (1+R^2*(d.Lp+d.Lq))*D := by nlinarith
  have hexp : Real.exp (d.sourceConstant*r^2) ≤ Real.exp (d.sourceConstant*R^2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsq d.sourceConstant_nonneg)
  calc
    _ ≤ (|t-s|+r^2*H)*Real.exp (d.sourceConstant*r^2) := hh
    _ ≤ ((1+R^2*(d.Lp+d.Lq))*D)*Real.exp (d.sourceConstant*R^2) :=
      mul_le_mul hfirst hexp (Real.exp_pos _).le (mul_nonneg (by positivity) hD)
    _ = d.valueConstant R*parameterDistance p q s m n t := by dsimp [valueConstant,D]; ring

end DiskRadialFamily
#print axioms DiskRadialFamily.jointEstimateData
#print axioms DiskRadialFamily.JointEstimateData.source_pair_bound
#print axioms DiskRadialFamily.JointEstimateData.uniform_value_bound

