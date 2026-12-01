import SignedGreenHarmonicCorrection
import ProjectionClassicalPointwisePoisson
import ProjectionPoissonAETransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open RadialPower.ProjectionWeak RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Once the independently constructed continuous harmonic representative is
identified a.e., the same-forcing uniqueness theorem identifies the actual
Poisson solution pointwise on the entire closed domain. Boundary zero is
then a proved equality from the harmonic datum, not a trace label. -/
theorem correction_representative_identifies_solution {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f N H K P : E → ℝ}
    (hN : ContDiff ℝ 1 N) (hNH : IsH01Poisson Ω f (fun x=>N x-H x))
    (hK : ContinuousOn K (closure Ω)) (ha : K =ᵐ[volume.restrict Ω] H)
    (hb : EqOn K N (frontier Ω))
    (hP : IsH01Poisson Ω f P) (hPc : ContinuousOn P (closure Ω)) :
    IsH01Poisson Ω f (fun x=>N x-K x) ∧
    EqOn P (fun x=>N x-K x) (closure Ω) ∧ EqOn P (fun _=>0) (frontier Ω) := by
  have hae : (fun x=>N x-H x) =ᵐ[volume.restrict Ω] (fun x=>N x-K x) := by
    filter_upwards [ha] with x hx
    rw [hx]
  have hQ : IsH01Poisson Ω f (fun x=>N x-K x) := hNH.congr_ae hae
  have he : EqOn P (fun x=>N x-K x) (closure Ω) :=
    continuous_weak_representatives_unique_on_closure hΩ hPc
      (hN.continuous.continuousOn.sub hK) (hP.ae_unique hΩ hΩb hQ) EventuallyEq.rfl
  refine ⟨hQ,he,?_⟩
  intro x hx
  rw [he (frontier_subset_closure hx)]
  change N x-K x=0
  rw [hb hx,sub_self]

/-- Genuine boundary C1 regularity of the actual harmonic representative
passes to the identified Poisson representative by ordinary within calculus. -/
theorem correction_representative_contDiffOn {Ω : Set E}
    {N K P : E → ℝ} (hN : ContDiff ℝ 1 N)
    (hK : ContDiffOn ℝ 1 K (closure Ω))
    (he : EqOn P (fun x=>N x-K x) (closure Ω)) :
    ContDiffOn ℝ 1 P (closure Ω) :=
  (hN.contDiffOn.sub hK).congr he

end RadialPower.SignedGreen
