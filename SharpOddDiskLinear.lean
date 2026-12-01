import SharpOddDiskHolder
import SignedGreenPoissonAddition
import LinearDirichletData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open SignedGreen ProjectionWeak DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

def oddDiskDirichletConstant {α : ℝ≥0} (hα : 0<α) (hα1 : α<1)
    (S R : ℝ) (hR : 0<R) : ℝ :=
  (supported_odd_disk_dirichlet_holder hα hα1 S R hR).choose

theorem oddDiskDirichletConstant_pos {α : ℝ≥0} (hα : 0<α) (hα1 : α<1)
    (S R : ℝ) (hR : 0<R) : 0<oddDiskDirichletConstant hα hα1 S R hR :=
  (supported_odd_disk_dirichlet_holder hα hα1 S R hR).choose_spec.1

/-- One fixed actual Dirichlet representative, chosen with all proved
regularity properties. All subsequent operators use this same choice. -/
def oddDiskDirichletPotential {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (f : FlatHolderData α S) : E → ℝ :=
  ((supported_odd_disk_dirichlet_holder hα hα1 S R hR).choose_spec.2 f).choose

theorem oddDiskDirichletPotential_spec {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (f : FlatHolderData α S) :
    let P := oddDiskDirichletPotential hα hα1 hR f
    ContDiffOn ℝ 1 P (closedBall (0:E) R) ∧
    IsH01Poisson (ball (0:E) R) (oddReflection (fun z=>f.1 z) ∘ planeComplex) P ∧
    EqOn P (fun _=>0) (sphere (0:E) R) ∧
    (∀ x∈closedBall (0:E) R,x 1=0 → P x=0) ∧
    (∀ x∈closedBall (0:E) R,
      |P x|+‖fderivWithin ℝ P (closedBall (0:E) R) x‖≤
        oddDiskDirichletConstant hα hα1 S R hR*‖f‖) ∧
    (∀ x∈ball (0:ℂ) R,0≤x.im →
      ContDiffWithinAt ℝ 2 (P ∘ planeComplex.symm) {z : ℂ | 0≤z.im} x) ∧
    (∀ r : ℝ,0<r → r<R → ∃ B : ℝ≥0,HolderOnWith B α
      (iteratedFDerivWithin ℝ 2 (P ∘ planeComplex.symm) {z : ℂ | 0≤z.im})
      (flatHalfDisk r)) :=
  ((supported_odd_disk_dirichlet_holder hα hα1 S R hR).choose_spec.2 f).choose_spec

theorem oddDiskDirichletPotential_add {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (f g : FlatHolderData α S) :
    EqOn (oddDiskDirichletPotential hα hα1 hR (f+g))
      (oddDiskDirichletPotential hα hα1 hR f + oddDiskDirichletPotential hα hα1 hR g)
      (closedBall (0:E) R) := by
  have hf := oddDiskDirichletPotential_spec hα hα1 hR f
  have hg := oddDiskDirichletPotential_spec hα hα1 hR g
  have hfg := oddDiskDirichletPotential_spec hα hα1 hR (f+g)
  have hs : (oddReflection (fun z=>(f+g).1 z) ∘ planeComplex) =
      (fun x => (oddReflection (fun z=>f.1 z) ∘ planeComplex) x+
        (oddReflection (fun z=>g.1 z) ∘ planeComplex) x) := by
    change (oddReflection ((fun z=>f.1 z)+(fun z=>g.1 z)) ∘ planeComplex)=_
    rw [oddReflection_add_real]
    rfl
  have hp := hfg.2.1
  rw [hs] at hp
  have he := continuous_dirichlet_representatives_unique isOpen_ball isBounded_ball
    hp (isH01Poisson_add isOpen_ball hf.2.1 hg.2.1)
    (by simpa only [closure_ball (0:E) hR.ne'] using hfg.1.continuousOn)
    (by
      rw [closure_ball (0:E) hR.ne']
      intro x hx
      exact (hf.1 x hx).continuousWithinAt.add (hg.1 x hx).continuousWithinAt)
  intro x hx
  exact he (by simpa only [closure_ball (0:E) hR.ne'] using hx)

theorem oddDiskDirichletPotential_smul {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (a : ℝ) (f : FlatHolderData α S) :
    EqOn (oddDiskDirichletPotential hα hα1 hR (a • f))
      (a • oddDiskDirichletPotential hα hα1 hR f) (closedBall (0:E) R) := by
  have hf := oddDiskDirichletPotential_spec hα hα1 hR f
  have haf := oddDiskDirichletPotential_spec hα hα1 hR (a • f)
  have hs : (oddReflection (fun z=>(a • f).1 z) ∘ planeComplex) =
      (fun x => a*(oddReflection (fun z=>f.1 z) ∘ planeComplex) x) := by
    change (oddReflection (a • (fun z=>f.1 z)) ∘ planeComplex)=_
    rw [oddReflection_smul_real]
    rfl
  have hp := haf.2.1
  rw [hs] at hp
  have he := continuous_dirichlet_representatives_unique isOpen_ball isBounded_ball
    hp (ProjectedLinear.isH01Poisson_smul isOpen_ball hf.2.1 a)
    (by simpa only [closure_ball (0:E) hR.ne'] using haf.1.continuousOn)
    (by
      rw [closure_ball (0:E) hR.ne']
      intro x hx
      exact continuousWithinAt_const.mul (hf.1 x hx).continuousWithinAt)
  intro x hx
  exact he (by simpa only [closure_ball (0:E) hR.ne'] using hx)

def oddDiskComplexPotential {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (f : FlatHolderData α S) : ℂ → ℝ :=
  oddDiskDirichletPotential hα hα1 hR f ∘ planeComplex.symm

theorem oddDiskComplexPotential_C2 {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (f : FlatHolderData α S)
    {x : ℂ} (hx : x∈ball (0:ℂ) R) (hi : 0≤x.im) :
    ContDiffWithinAt ℝ 2 (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} x :=
  (oddDiskDirichletPotential_spec hα hα1 hR f).2.2.2.2.2.1 x hx hi

theorem oddDiskComplexPotential_add_eventuallyEq {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (f g : FlatHolderData α S)
    {x : ℂ} (hx : x∈ball (0:ℂ) R) :
    oddDiskComplexPotential hα hα1 hR (f+g) =ᶠ[𝓝 x]
      oddDiskComplexPotential hα hα1 hR f + oddDiskComplexPotential hα hα1 hR g := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact oddDiskDirichletPotential_add hα hα1 hR f g
    (by simpa only [mem_closedBall,dist_zero_right,planeComplex.symm.norm_map]
      using (mem_ball_zero_iff.mp hy).le)

theorem oddDiskComplexPotential_smul_eventuallyEq {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (a : ℝ) (f : FlatHolderData α S)
    {x : ℂ} (hx : x∈ball (0:ℂ) R) :
    oddDiskComplexPotential hα hα1 hR (a • f) =ᶠ[𝓝 x]
      a • oddDiskComplexPotential hα hα1 hR f := by
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact oddDiskDirichletPotential_smul hα hα1 hR a f
    (by simpa only [mem_closedBall,dist_zero_right,planeComplex.symm.norm_map]
      using (mem_ball_zero_iff.mp hy).le)

/-- Actual within-jets of the chosen Dirichlet solution, including the second
jet at the flat boundary. Linearity follows from weak Dirichlet uniqueness. -/
def oddDiskJetLinear {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hrR : r<R) (j : ℕ) (hj : j≤2) :
    FlatHolderData α S →ₗ[ℝ]
      C(flatHalfDisk r,ContinuousMultilinearMap ℝ (fun _ : Fin j=>ℂ) ℝ) where
  toFun f := ⟨fun x=>iteratedFDerivWithin ℝ j (oddDiskComplexPotential hα hα1 hR f)
    {z : ℂ | 0≤z.im} x,by
    apply continuousOn_iff_continuous_domRestrict.mp
    intro x hx
    have hxR : x∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (hx.1.trans_lt hrR)
    exact ((oddDiskComplexPotential_C2 hα hα1 hR f hxR hx.2).continuousWithinAt_iteratedFDerivWithin complex_upper_uniqueDiff
        (by exact_mod_cast hj) hx.2).mono (fun _ hy=>hy.2)⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro x
    have hxR : (x:ℂ)∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (x.2.1.trans_lt hrR)
    have he := oddDiskComplexPotential_add_eventuallyEq hα hα1 hR f g hxR
    change iteratedFDerivWithin ℝ j (oddDiskComplexPotential hα hα1 hR (f+g)) _ x=_
    rw [(he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq he.self_of_nhds j]
    exact iteratedFDerivWithin_add_apply
      ((oddDiskComplexPotential_C2 hα hα1 hR f hxR x.2.2).of_le (by exact_mod_cast hj))
      ((oddDiskComplexPotential_C2 hα hα1 hR g hxR x.2.2).of_le (by exact_mod_cast hj))
      complex_upper_uniqueDiff x.2.2
  map_smul' a f := by
    apply ContinuousMap.ext
    intro x
    have hxR : (x:ℂ)∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (x.2.1.trans_lt hrR)
    have he := oddDiskComplexPotential_smul_eventuallyEq hα hα1 hR a f hxR
    change iteratedFDerivWithin ℝ j (oddDiskComplexPotential hα hα1 hR (a • f)) _ x=_
    rw [(he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq he.self_of_nhds j]
    exact iteratedFDerivWithin_const_smul_apply
      ((oddDiskComplexPotential_C2 hα hα1 hR f hxR x.2.2).of_le (by exact_mod_cast hj))
      complex_upper_uniqueDiff x.2.2

@[simp] theorem oddDiskJetLinear_apply {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hrR : r<R) (j : ℕ) (hj : j≤2)
    (f : FlatHolderData α S) (x : flatHalfDisk r) :
    oddDiskJetLinear hα hα1 hR hrR j hj f x=
      iteratedFDerivWithin ℝ j (oddDiskComplexPotential hα hα1 hR f)
        {z : ℂ | 0≤z.im} x := rfl

end RadialPower.SharpSchauder
