import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter ContinuousLinearMap
open scoped Topology ContDiff
noncomputable section

namespace RadialPower
variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def rootTimePartial (f : P × ℝ → F) (z : P × ℝ) : F :=
  deriv (fun t => f (z.1,t)) z.2

def rootParameterPartial (f : P × ℝ → F) (z : P × ℝ) : P →L[ℝ] F :=
  fderiv ℝ (fun p => f (p,z.2)) z.1

theorem rootTimePartial_eq (f : P × ℝ → F) (hf : Differentiable ℝ f) (z : P × ℝ) :
    rootTimePartial f z = fderiv ℝ f z (0,1) := by
  exact ((hf z).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv

theorem rootParameterPartial_eq (f : P × ℝ → F) (hf : Differentiable ℝ f)
    (z : P × ℝ) : rootParameterPartial f z =
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P ℝ) := by
  exact ((hf z).hasFDerivAt.comp z.1
    ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))).fderiv

theorem contDiff_rootTimePartial {f : P × ℝ → F} {n : ℕ}
    (hf : ContDiff ℝ (n+1) f) : ContDiff ℝ n (rootTimePartial f) := by
  have hd := hf.fderiv_right (m := (n : ℕ∞ω)) le_rfl
  have heq : rootTimePartial f = fun z => fderiv ℝ f z (0,1) :=
    funext (rootTimePartial_eq f (hf.differentiable (by simp)))
  rw [heq]
  exact hd.clm_apply contDiff_const

theorem contDiff_rootParameterPartial {f : P × ℝ → F} {n : ℕ}
    (hf : ContDiff ℝ (n+1) f) : ContDiff ℝ n (rootParameterPartial f) := by
  have hd := hf.fderiv_right (m := (n : ℕ∞ω)) le_rfl
  have heq : rootParameterPartial f = fun z =>
      (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ P ℝ) :=
    funext (rootParameterPartial_eq f (hf.differentiable (by simp)))
  rw [heq]
  exact hd.clm_comp contDiff_const

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem rootTimePartial_odd {f : P × ℝ → F}
    (he : ∀ p t, f (p,-t) = f (p,t)) (p : P) (t : ℝ) :
    rootTimePartial f (p,-t) = -rootTimePartial f (p,t) := by
  have hh : (fun s => f (p,-s)) = (fun s => f (p,s)) := funext (he p)
  have hh' := congrArg (fun g : ℝ → F => deriv g t) hh
  rw [deriv_comp_neg (fun s => f (p,s))] at hh'
  exact neg_eq_iff_eq_neg.mp hh'

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem rootTimePartial_twice_even {f : P × ℝ → F}
    (he : ∀ p t, f (p,-t) = f (p,t)) (p : P) (t : ℝ) :
    rootTimePartial (rootTimePartial f) (p,-t) =
      rootTimePartial (rootTimePartial f) (p,t) := by
  have hh : (fun s => rootTimePartial f (p,-s)) =
      (fun s => -rootTimePartial f (p,s)) := funext (rootTimePartial_odd he p)
  have hh' := congrArg (fun g : ℝ → F => deriv g t) hh
  rw [deriv_comp_neg (fun s => rootTimePartial f (p,s))] at hh'
  change -deriv (fun s => rootTimePartial f (p,s)) (-t) =
    deriv (-(fun s => rootTimePartial f (p,s))) t at hh'
  rw [deriv.neg] at hh'
  exact neg_inj.mp hh'

theorem rootParameterPartial_even {f : P × ℝ → F}
    (he : ∀ p t, f (p,-t) = f (p,t)) (p : P) (t : ℝ) :
    rootParameterPartial f (p,-t) = rootParameterPartial f (p,t) := by
  have hh : (fun q => f (q,-t)) = (fun q => f (q,t)) := funext (fun q => he q t)
  exact congrArg (fun g : P → F => fderiv ℝ g p) hh

def evenRootTimeDerivative (f : P × ℝ → F) (z : P × ℝ) : F :=
  (1/2 : ℝ) • DifferentialGeometry.Integral.radialIntegral 0
    (fun t => rootTimePartial (rootTimePartial f) (z.1,t)) z.2

theorem contDiff_evenRootTimeDerivative {f : P × ℝ → F} {n : ℕ}
    (hf : ContDiff ℝ (n+2) f) : ContDiff ℝ n (evenRootTimeDerivative f) := by
  have h1 : ContDiff ℝ (n+1) (rootTimePartial f) :=
    contDiff_rootTimePartial (n := n+1) (by convert hf using 1; push_cast; ring)
  have h2 := contDiff_rootTimePartial h1
  have hi := DifferentialGeometry.Integral.contDiffOn_radialIntegral_joint
    (n : ℕ∞) 0 isOpen_univ isOpen_univ (convex_univ.starConvex (mem_univ 0))
    (f := fun p t => rootTimePartial (rootTimePartial f) (p,t))
    (by convert h2.contDiffOn (s := (univ : Set (P × ℝ))) using 1 <;>
          first | rfl | simp)
  have hh : ContDiff ℝ n (fun p : P × ℝ => DifferentialGeometry.Integral.radialIntegral 0
      (fun t => rootTimePartial (rootTimePartial f) (p.1,t)) p.2) := by
    apply contDiffOn_univ.mp
    convert hi using 1 <;> simp
  exact hh.const_smul (1/2 : ℝ)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem evenRootTimeDerivative_even {f : P × ℝ → F}
    (he : ∀ p t, f (p,-t) = f (p,t)) (p : P) (t : ℝ) :
    evenRootTimeDerivative f (p,-t) = evenRootTimeDerivative f (p,t) := by
  unfold evenRootTimeDerivative DifferentialGeometry.Integral.radialIntegral
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  simp only [smul_eq_mul, pow_zero, one_smul, mul_neg]
  exact rootTimePartial_twice_even he p (s*t)

def evenRootDifferential (f : P × ℝ → F) (z : P × ℝ) : (P × ℝ) →L[ℝ] F :=
  (rootParameterPartial f z).coprod (toSpanSingleton ℝ (evenRootTimeDerivative f z))

theorem contDiff_evenRootDifferential {f : P × ℝ → F} {n : ℕ}
    (hf : ContDiff ℝ (n+2) f) : ContDiff ℝ n (evenRootDifferential f) := by
  have hp := contDiff_rootParameterPartial (n := n)
    (hf.of_le (by exact_mod_cast (Nat.le_add_right (n+1) 1)))
  have ht := contDiff_evenRootTimeDerivative hf
  have hts : ContDiff ℝ n (fun z => toSpanSingleton ℝ (evenRootTimeDerivative f z)) :=
    (toSpanSingletonLIE ℝ F).contDiff.comp ht
  exact (hp.clm_comp (contDiff_const : ContDiff ℝ n
    (fun _ : P × ℝ => ContinuousLinearMap.fst ℝ P ℝ))).add
    (hts.clm_comp (contDiff_const : ContDiff ℝ n
    (fun _ : P × ℝ => ContinuousLinearMap.snd ℝ P ℝ)))

theorem evenRootDifferential_even {f : P × ℝ → F}
    (he : ∀ p t, f (p,-t) = f (p,t)) (p : P) (t : ℝ) :
    evenRootDifferential f (p,-t) = evenRootDifferential f (p,t) := by
  simp only [evenRootDifferential, rootParameterPartial_even he,
    evenRootTimeDerivative_even he]

end RadialPower

#print axioms RadialPower.rootTimePartial
#print axioms RadialPower.rootParameterPartial
#print axioms RadialPower.rootTimePartial_eq
#print axioms RadialPower.rootParameterPartial_eq
#print axioms RadialPower.contDiff_rootTimePartial
#print axioms RadialPower.contDiff_rootParameterPartial
#print axioms RadialPower.rootTimePartial_odd
#print axioms RadialPower.rootTimePartial_twice_even
#print axioms RadialPower.rootParameterPartial_even
#print axioms RadialPower.evenRootTimeDerivative
#print axioms RadialPower.contDiff_evenRootTimeDerivative
#print axioms RadialPower.evenRootTimeDerivative_even
#print axioms RadialPower.evenRootDifferential
#print axioms RadialPower.contDiff_evenRootDifferential
#print axioms RadialPower.evenRootDifferential_even
