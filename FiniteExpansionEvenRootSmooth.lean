import FiniteExpansionEvenRootDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Filter
open scoped Topology ContDiff
noncomputable section
universe u

namespace RadialPower
variable {P : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Each two orders of signed-variable regularity give one genuine joint order
on the physical closed half-plane. The derivative is proved, not assumed. -/
theorem contDiffOn_evenRootCompose (N : ℕ)
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : P × ℝ → F} (hf : ContDiff ℝ (2*N : ℕ) f)
    (he : ∀ p t, f (p,-t) = f (p,t)) :
    ContDiffOn ℝ N (evenRootCompose f) (univ ×ˢ Ici 0) := by
  induction N generalizing F with
  | zero =>
      apply contDiffOn_zero.mpr
      exact (evenRootCompose_continuous hf.continuous).continuousOn
  | succ N ih =>
      have hs : UniqueDiffOn ℝ ((univ : Set P) ×ˢ Ici (0 : ℝ)) :=
        uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)
      have hf' : ContDiff ℝ ((2*N : ℕ)+2) f := by
        convert hf using 1; push_cast; ring
      have hD : ContDiff ℝ (2*N : ℕ) (evenRootDifferential f) :=
        contDiff_evenRootDifferential (n := 2*N) hf'
      have hi := ih hD (evenRootDifferential_even he)
      have h2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast (by omega : 2 ≤ 2*(N+1)))
      change ContDiffOn ℝ ((N : ℕ∞ω)+1) (evenRootCompose f) (univ ×ˢ Ici 0)
      apply (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hs).2
      refine ⟨by simp, evenRootCompose (evenRootDifferential f), hi, ?_⟩
      intro z hz
      exact evenRootCompose_hasFDerivWithinAt h2 he z

end RadialPower

#print axioms RadialPower.contDiffOn_evenRootCompose
