import ProjectionPhysicalRemainder
import ProjectionAnnularHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionCell
open ProjectionTail ProjectionSpatial

def physicalRemainderU {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (ell : ℝ) (ξ : Plane) (x : Plane) : ℝ :=
  let L := p*concentrationRate κ+ell
  (amplitudeU p (κ*p) L/(κ*p))*
    logTailRemainder a.u (massA a) (tailC a) (‖x-ξ‖/Real.exp (-L))

def physicalRemainderV {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (ell : ℝ) (ξ : Plane) (x : Plane) : ℝ :=
  let L := p*concentrationRate κ+ell
  (amplitudeV p (κ*p) L/p)*
    logTailRemainder a.v (massB a) (tailD a) (‖x-ξ‖/Real.exp (-L))

/-- Uniform true spatial C3 and Hessian Holder estimates for the literal
physical remainder pair. In particular these apply to every boundary
trace contained in such an annulus. No harmonic extension is assumed. -/
theorem actual_physical_remainder_holder {k₀ k₁ m l u d R E α : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E)
    (hα : 0 < α) (hα1 : α < 1) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      1 < p ∧ 1 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s, ∀ ξ : Plane,
      (∀ x : Plane, d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R →
        ContDiffAt ℝ 3 (physicalRemainderU a ell ξ) x ∧
        ContDiffAt ℝ 3 (physicalRemainderV a ell ξ) x ∧
        ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) x‖+
          ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) x‖ ≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
      ∀ x y : Plane, d ≤ ‖x-ξ‖ → ‖x-ξ‖ ≤ R → d ≤ ‖y-ξ‖ → ‖y-ξ‖ ≤ R →
        ‖iteratedFDeriv ℝ 2 (physicalRemainderU a ell ξ) y-
          iteratedFDeriv ℝ 2 (physicalRemainderU a ell ξ) x‖+
        ‖iteratedFDeriv ℝ 2 (physicalRemainderV a ell ξ) y-
          iteratedFDeriv ℝ 2 (physicalRemainderV a ell ξ) x‖ ≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p*‖y-x‖^α := by
  obtain ⟨P,D,hP,hD,hphysical⟩ := actual_physical_remainder_three_jets
    (R := R+d) hJ hk₀ hk hm (show 0 < d/2 by positivity) hE
  obtain ⟨K,hK,hholder⟩ := annular_hessian_holder (R := R) hd hα hα1
  let C := (1+2*K)*D
  have hDC : D ≤ C := by dsimp [C]; nlinarith
  have hKC : 2*K*D ≤ C := by dsimp [C]; nlinarith
  refine ⟨P,C,hP,by dsimp [C]; positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp1,hq1,hstart,ha⟩ := hphysical p κ s ell hp hκ hs hell
  have hp0 : 0 < p := zero_lt_one.trans hp1
  let e : ℝ := (Real.exp (-(p*concentrationRate κ)))^(m-2)
  have he : 0 ≤ e := Real.rpow_nonneg (Real.exp_pos _).le _
  have hL : 0 ≤ D*e/p := div_nonneg (mul_nonneg hD.le he) hp0.le
  refine ⟨hp1,hq1,hstart,?_⟩
  intro a ξ
  have hat (z : Plane) (hz : d/2 ≤ ‖z-ξ‖) (hzR : ‖z-ξ‖ ≤ R+d) :
      ContDiffAt ℝ 3 (physicalRemainderU a ell ξ) z ∧
      ContDiffAt ℝ 3 (physicalRemainderV a ell ξ) z ∧
      ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (physicalRemainderU a ell ξ) z‖+
        ‖iteratedFDeriv ℝ n (physicalRemainderV a ell ξ) z‖ ≤ D*e/p :=
    ha a ξ z hz hzR
  constructor
  · intro x hx hxR
    obtain ⟨hu,hv,hj⟩ := hat x (by linarith) (by linarith)
    refine ⟨hu,hv,?_⟩
    intro n hn
    exact (hj n hn).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hDC he) hp0.le)
  · intro x y hx hxR hy hyR
    have hU := hholder (physicalRemainderU a ell ξ) (D*e/p) ξ hL
      (fun z hz hzR => (hat z hz hzR).1)
      (fun z hz hzR n hn => (le_add_of_nonneg_right (norm_nonneg _)).trans ((hat z hz hzR).2.2 n hn))
      x y hx hxR hy hyR
    have hV := hholder (physicalRemainderV a ell ξ) (D*e/p) ξ hL
      (fun z hz hzR => (hat z hz hzR).2.1)
      (fun z hz hzR n hn => (le_add_of_nonneg_left (norm_nonneg _)).trans ((hat z hz hzR).2.2 n hn))
      x y hx hxR hy hyR
    calc
      _ ≤ 2*K*(D*e/p)*‖y-x‖^α := by linarith
      _ = (2*K*D)*(e/p)*‖y-x‖^α := by ring
      _ ≤ C*(e/p)*‖y-x‖^α := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKC (div_nonneg he hp0.le))
        (Real.rpow_nonneg (norm_nonneg _) _)
      _ = C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p*‖y-x‖^α := by dsimp [e]; ring

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionCell.actual_physical_remainder_holder
