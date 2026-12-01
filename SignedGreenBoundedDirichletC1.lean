import SignedGreenHarmonicC1Construction
import SignedGreenHarmonicCorrection
import SignedGreenCorrectionRepresentative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem bounded_forcing_dirichlet_C1 {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : E → ℝ, AEStronglyMeasurable f (volume.restrict Ω) →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂volume.restrict Ω, |f x| ≤ M) →
      ∃ P : E → ℝ, ContDiffOn ℝ 1 P (closure Ω) ∧ IsH01Poisson Ω f P ∧
        EqOn P (fun _ => 0) (frontier Ω) ∧
        (∀ x ∈ closure Ω, |P x|+‖fderivWithin ℝ P (closure Ω) x‖ ≤ C*M) ∧
        ∀ Q : E → ℝ, IsH01Poisson Ω f Q → Q =ᵐ[volume.restrict Ω] P := by
  obtain ⟨R,A,hR,hA,hΩR,hH⟩ := harmonic_C1_holder_datum hΩ hΩb hgraph
  have hΩR' : Ω ⊆ closedBall (0:E) (R+1) :=
    subset_closure.trans (hΩR.trans (closedBall_subset_closedBall (by linarith)))
  obtain ⟨B,hB,hN⟩ := domain_bounded_newton_C1_holder hΩ (by linarith : 0<R+1) hΩR'
    (by norm_num : (0:ℝ)<3/4) (by norm_num : (3/4:ℝ)<1)
  refine ⟨(1+2*A)*B,by positivity,?_⟩
  intro f hf M hM hb
  obtain ⟨N,hNc,_hNe,hNb,hNh,hforce⟩ := hN f hf M hM hb
  have hBM : 0 ≤ B*M := mul_nonneg hB.le hM
  have hNN (x : E) : |N x| ≤ B*M := (le_add_of_nonneg_right (norm_nonneg _)).trans (hNb x)
  obtain ⟨g,hgc,hgw,hgt,hgb,hgbound⟩ := hH N hNc (B*M) (B*M) hBM hBM hNN
    (fun y hy z hz => hNh y z (mem_closedBall_zero_iff.mp hy) (mem_closedBall_zero_iff.mp hz))
  let P : E → ℝ := fun x => N x-g x
  have hPc : ContDiffOn ℝ 1 P (closure Ω) := hNc.contDiffOn.sub hgc
  have hP : IsH01Poisson Ω f P := isH01Poisson_of_C1_harmonic_correction hΩ hΩb hNc hforce hgw hgt
  refine ⟨P,hPc,hP,?_,?_,fun Q hQ => hQ.ae_unique hΩ hΩb hP⟩
  · intro x hx
    change N x-g x=0
    rw [hgb hx,sub_self]
  · intro x hx
    have hu := finite_C4_uniqueDiffOn_closure hΩ hΩb hgraph x hx
    have hdN : HasFDerivWithinAt N (fderiv ℝ N x) (closure Ω) x := (hNc.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
    have hdg := (hgc.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
    have he : fderivWithin ℝ P (closure Ω) x=fderiv ℝ N x-fderivWithin ℝ g (closure Ω) x :=
      (hdN.sub hdg).fderivWithin hu
    rw [he]
    have hv : |P x| ≤ |N x|+|g x| := abs_sub _ _
    have hd := norm_sub_le (fderiv ℝ N x) (fderivWithin ℝ g (closure Ω) x)
    have hn := hNb x
    have hg := hgbound x hx
    nlinarith

theorem bounded_forcing_existing_solution_C1 {Ω : Set E}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C4GraphBoundaryAt Ω x) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : E → ℝ, AEStronglyMeasurable f (volume.restrict Ω) →
      ∀ M : ℝ, 0 ≤ M → (∀ᵐ x ∂volume.restrict Ω, |f x| ≤ M) →
      ∀ Q : E → ℝ, IsH01Poisson Ω f Q → ContinuousOn Q (closure Ω) →
        ContDiffOn ℝ 1 Q (closure Ω) ∧ EqOn Q (fun _ => 0) (frontier Ω) ∧
        ∀ x ∈ closure Ω, |Q x|+‖fderivWithin ℝ Q (closure Ω) x‖ ≤ C*M := by
  obtain ⟨C,hC,hmain⟩ := bounded_forcing_dirichlet_C1 hΩ hΩb hgraph
  refine ⟨C,hC,?_⟩
  intro f hf M hM hb Q hQ hQc
  obtain ⟨P,hPc,hP,hPb,hbound,hunique⟩ := hmain f hf M hM hb
  have he : EqOn Q P (closure Ω) := continuous_weak_representatives_unique_on_closure
    hΩ hQc hPc.continuousOn (hunique Q hQ) EventuallyEq.rfl
  refine ⟨hPc.congr he,fun x hx => (he (frontier_subset_closure hx)).trans (hPb hx),?_⟩
  intro x hx
  rw [he hx,fderivWithin_congr he (he hx)]
  exact hbound x hx

end RadialPower.SignedGreen

