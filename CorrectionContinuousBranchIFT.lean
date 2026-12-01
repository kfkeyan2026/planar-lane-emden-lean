import Mathlib.Analysis.Calculus.ImplicitContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Filter
open scoped Topology ContDiff

namespace RadialPower.TransportCorrection
variable {P E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The implicit function theorem applies to the already selected continuous
solution branch: local uniqueness identifies it with the genuine C1 branch. -/
theorem continuous_zero_branch_contDiffAt
    (F : P × E → E) (z : P → E) (a : P)
    (hF : ContDiffAt ℝ 1 F (a,z a)) (hz : ContinuousAt z a)
    (hzero : ∀ᶠ b in 𝓝 a, F (b,z b)=0)
    (hi : (fderiv ℝ F (a,z a) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible) :
    ContDiffAt ℝ 1 z a := by
  have hn : (1 : ℕ∞ω) ≠ 0 := by norm_num
  let g := hF.implicitFunction hn hi
  have hg : ContDiffAt ℝ 1 g a := hF.contDiffAt_implicitFunction hn hi
  have ht : Tendsto (fun b => (b,z b)) (𝓝 a) (𝓝 (a,z a)) :=
    (continuousAt_id.prodMk hz).tendsto
  have he : z =ᶠ[𝓝 a] g := by
    filter_upwards [ht.eventually (hF.eventually_apply_eq_iff_implicitFunction hn hi), hzero]
      with b hb hbzero
    exact (hb.mp (hbzero.trans hzero.self_of_nhds.symm)).symm
  exact hg.congr_of_eventuallyEq he

/-- A true derivative of the unknown-variable slice supplied as a continuous
linear equivalence establishes the invertibility premise of the same-branch theorem. -/
theorem continuous_zero_branch_contDiffAt_of_equiv
    (F : P × E → E) (z : P → E) (a : P)
    (hF : ContDiffAt ℝ 1 F (a,z a)) (hz : ContinuousAt z a)
    (hzero : ∀ᶠ b in 𝓝 a, F (b,z b)=0)
    (e : E ≃L[ℝ] E)
    (he : HasFDerivAt (fun u => F (a,u)) (e : E →L[ℝ] E) (z a)) :
    ContDiffAt ℝ 1 z a := by
  apply continuous_zero_branch_contDiffAt F z a hF hz hzero
  have hin : HasFDerivAt (fun u : E => (a,u)) (ContinuousLinearMap.inr ℝ P E) (z a) := by
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
      ((ContinuousLinearMap.inr ℝ P E).hasFDerivAt (x := z a)).const_add (a,0)
  have hd := (hF.differentiableAt (by norm_num)).hasFDerivAt.comp (z a) hin
  have heq : fderiv ℝ F (a,z a) ∘L ContinuousLinearMap.inr ℝ P E =
      (e : E →L[ℝ] E) := hd.unique he
  rw [heq]
  exact ContinuousLinearMap.isInvertible_equiv

end RadialPower.TransportCorrection
