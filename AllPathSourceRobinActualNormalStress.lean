import AllPathSourceRobinBoundaryNormal
import AllPathSourceRobinActualBoundaryGradient

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology RealInnerProductSpace
namespace PlanarPDE.AllPathSourceRobin
open NormalizedBoundary RadialPower.ReducedEquations
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- Actual positive Dirichlet solutions have a common normal stress at every
boundary point, with a constant depending only on the original domain.
This is pointwise and does not postulate a surface measure or a Gauss formula. -/
theorem actual_boundary_normal_stress_mass_bound (D : Domain)
    (hg : ∀ x ∈ frontier D.region,C4GraphBoundaryAt D.region x) :
    ∃ C : ℝ,0<C ∧ ∀ p q : ℝ,2≤p → 2≤q → ∀ Z : Solution D p q,
      ∀ x∈frontier D.region,∃ n : Plane,‖n‖=1 ∧
        let L := fderivWithin ℝ Z.u (closure D.region) x
        let M := fderivWithin ℝ Z.v (closure D.region) x
        L=L n • innerSL ℝ n ∧ M=M n • innerSL ℝ n ∧
        crossStress ((toDual ℝ Plane).symm L) ((toDual ℝ Plane).symm M) n =
          (L n*M n) • n ∧
        |L n*M n| ≤ C*(∫ y in D.region,(Z.v y)^p)*(∫ y in D.region,(Z.u y)^q) := by
  obtain ⟨A,hA,hb⟩ := actual_boundary_gradient_mass_bound D hg
  refine ⟨A^2,sq_pos_of_pos hA,?_⟩
  intro p q hp hq Z x hx
  obtain ⟨hu,hv,hbound⟩ := hb p q hp hq Z
  have hg2 : C2GraphBoundaryAt D.region x := by
    obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hG,hx',hΩ⟩ := hg x hx
    exact ⟨e,a,ψ,I,W,c,hW,hI,hψ.of_le (by norm_num),hc,hG,hx',hΩ⟩
  obtain ⟨n,hn,hLn,hMn⟩ := actual_C2_zero_trace_common_normal D.isOpen hg2 hu hv
    Z.boundary_u Z.boundary_v
  refine ⟨n,hn,hLn,hMn,crossStress_normal_covectors hn hLn hMn,?_⟩
  obtain ⟨hLu,hMv⟩ := hbound x hx
  have hLnB : |(fderivWithin ℝ Z.u (closure D.region) x) n| ≤
      A*(∫ y in D.region,(Z.v y)^p) := by
    have hh := (fderivWithin ℝ Z.u (closure D.region) x).le_opNorm n
    simpa only [hn,mul_one,Real.norm_eq_abs] using hh.trans (by simpa only [hn,mul_one] using hLu)
  have hMnB : |(fderivWithin ℝ Z.v (closure D.region) x) n| ≤
      A*(∫ y in D.region,(Z.u y)^q) := by
    have hh := (fderivWithin ℝ Z.v (closure D.region) x).le_opNorm n
    simpa only [hn,mul_one,Real.norm_eq_abs] using hh.trans (by simpa only [hn,mul_one] using hMv)
  have ha : 0≤A*(∫ y in D.region,(Z.v y)^p) := (abs_nonneg _).trans hLnB
  change |(fderivWithin ℝ Z.u (closure D.region) x) n *
      (fderivWithin ℝ Z.v (closure D.region) x) n| ≤ _
  rw [abs_mul]
  calc
    _ ≤ (A*(∫ y in D.region,(Z.v y)^p))*(A*(∫ y in D.region,(Z.u y)^q)) :=
      mul_le_mul hLnB hMnB (abs_nonneg _) ha
    _ = _ := by ring

end PlanarPDE.AllPathSourceRobin
