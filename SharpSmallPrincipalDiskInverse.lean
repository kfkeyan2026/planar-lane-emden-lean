import SharpSmallPrincipalNeumann

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped NNReal Topology ContDiff
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder ProjectionWeak SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

def actualPrincipalDiskSource {α : ℝ≥0} (a b g : FlatHolderData α 1)
    (u : ℂ → ℝ) : ℂ → ℝ :=
  fun z => g.1 z+
    (a.1 z*iteratedFDerivWithin ℝ 2 u {z : ℂ | 0≤z.im} z ![Complex.I,1]+
      b.1 z*iteratedFDerivWithin ℝ 2 u {z : ℂ | 0≤z.im} z ![Complex.I,Complex.I])

/-- Actual disk weak solutions of the small principal equation, with zero
diameter and a genuine uniform C2,alpha estimate on the inner half-disk.
The solution is the SAME chosen disk Dirichlet representative of the
Neumann forcing; neither its second derivatives nor their bounds are
assumed. Both constants precede all small coefficients and all data. -/
theorem actual_small_principal_disk_inverse {α : ℝ≥0}
    (hα : 0<α) (hα1 : α<1) :
    ∃ ε C : ℝ,0<ε ∧ 0<C ∧
      ∀ a b : FlatHolderData α 1,‖a‖+‖b‖≤ε →
      ∃ U : FlatHolderData α 1 →L[ℝ] FlatHolderData α 1,
        ∀ g : FlatHolderData α 1,
        let P := oddDiskDirichletPotential hα hα1 (by norm_num : (0:ℝ)<3) (U g)
        let u := oddDiskComplexPotential hα hα1 (by norm_num : (0:ℝ)<3) (U g)
        ‖U g‖≤2*‖g‖ ∧
        ContDiffOn ℝ 1 P (closedBall (0:E) 3) ∧
        IsH01Poisson (ball (0:E) 3)
          (oddReflection (actualPrincipalDiskSource a b g u) ∘ planeComplex) P ∧
        EqOn P (fun _=>0) (sphere (0:E) 3) ∧
        (∀ x∈closedBall (0:E) 3,x 1=0 → P x=0) ∧
        (∀ x∈flatHalfDisk 2,ContDiffWithinAt ℝ 2 u {z : ℂ | 0≤z.im} x) ∧
        (∀ x∈flatHalfDisk 2,
          |u x|+‖fderivWithin ℝ u {z : ℂ | 0≤z.im} x‖+
          ‖iteratedFDerivWithin ℝ 2 u {z : ℂ | 0≤z.im} x‖≤C*‖g‖) ∧
        (∀ x∈flatHalfDisk 2,∀ y∈flatHalfDisk 2,
          ‖iteratedFDerivWithin ℝ 2 u {z : ℂ | 0≤z.im} x-
            iteratedFDerivWithin ℝ 2 u {z : ℂ | 0≤z.im} y‖≤
            C*‖g‖*‖x-y‖^(α:ℝ)) := by
  obtain ⟨ε,hε,hInverse⟩ := fixedDisk_small_principal_forcing_inverse hα hα1
  obtain ⟨D,hD,hEstimate⟩ := supported_odd_disk_schauder hα hα1 1 3 2
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨ε,2*D,hε,by positivity,?_⟩
  intro a b hab
  obtain ⟨U,hU⟩ := hInverse a b hab
  refine ⟨U,?_⟩
  intro g
  dsimp only
  rcases hU g with ⟨hEq,hNorm,_⟩
  have hP := oddDiskDirichletPotential_spec hα hα1 (by norm_num : (0:ℝ)<3) (U g)
  have hSource : oddReflection (fun z=>(U g).1 z)=
      oddReflection (actualPrincipalDiskSource a b g
        (oddDiskComplexPotential hα hα1 (by norm_num : (0:ℝ)<3) (U g))) := by
    apply oddReflection_congr
    intro z hz
    have he := congrArg (fun f : FlatHolderData α 1=>f.1 z) hEq
    change (U g).1 z=g.1 z+(fixedDiskPrincipalOperator hα hα1 a b (U g)).1 z at he
    rw [fixedDiskPrincipalOperator_apply hα hα1 a b (U g) z hz.le] at he
    exact he
  refine ⟨hNorm,hP.1,?_,hP.2.2.1,hP.2.2.2.1,?_,?_,?_⟩
  · rw [←hSource]
    exact hP.2.1
  · intro x hx
    exact oddDiskComplexPotential_C2 hα hα1 (by norm_num : (0:ℝ)<3) (U g)
      (mem_ball_zero_iff.mpr (hx.1.trans_lt (by norm_num))) hx.2
  · intro x hx
    exact ((hEstimate (U g)).1 x hx).trans (by nlinarith [mul_le_mul_of_nonneg_left hNorm hD.le])
  · intro x hx y hy
    apply ((hEstimate (U g)).2 x hx y hy).trans
    have hn : D*‖U g‖≤(2*D)*‖g‖ := by nlinarith [mul_le_mul_of_nonneg_left hNorm hD.le]
    exact mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (norm_nonneg _) _)

end RadialPower.SharpSchauder
