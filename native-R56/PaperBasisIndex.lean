import PaperHessianGalerkin
import PublicHilbertExhaustion

set_option linter.deprecated false
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter ContinuousLinearMap
open scoped Topology
namespace PlanarArxiv.ProjectedSchur
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem basis_hessian_relative_index (basis : HilbertBasis ℕ ℝ H)
    (A B : H →L[ℝ] H) (ha : IsCompactOperator A) (hb : IsCompactOperator B)
    (hAs : IsSelfAdjoint A) (hBs : IsSelfAdjoint B)
    (hA : ∀ x, 0 ≤ inner ℝ (A x) x) (hB : ∀ x, 0 ≤ inner ℝ (B x) x)
    (hker : ∀ x, schur ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) x=0 → x=0) :
    ∃ d : ℕ,
      IsGreatest (PaperRelativeIndex.negativeDimensions (fun x =>
        inner ℝ (schur ((1/2:ℝ) • (A+B)) ((1/2:ℝ) • (B-A)) x) x)) d ∧
      ∀ᶠ n in atTop,
        IsGreatest (PaperRelativeIndex.negativeDimensions
          (fun z : PublicHilbertExhaustion.U basis n × PublicHilbertExhaustion.U basis n =>
            physicalHessian A B (z.1,z.2))) (n+d) := by
  have hdense : ⊤ ≤ (⨆ n, PublicHilbertExhaustion.U basis n).topologicalClosure := by
    rw [PublicHilbertExhaustion.topologicalClosure_iSup_U]
  obtain ⟨d,hd,hevent⟩ := hessian_galerkin_relative_index (PublicHilbertExhaustion.U basis)
    (PublicHilbertExhaustion.monotone_U basis) hdense A B ha hb hAs hBs hA hB hker
  refine ⟨d,hd,?_⟩
  filter_upwards [hevent] with n hn
  simpa only [PublicHilbertExhaustion.finrank_U] using hn

end PlanarArxiv.ProjectedSchur
