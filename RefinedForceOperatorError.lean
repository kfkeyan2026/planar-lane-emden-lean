import ReducedC1CanonicalStressDerivative
import RefinedForceFirstVariation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The first-variation estimate is uniform in every unit configuration
direction and therefore controls the true Fréchet operator norm. All
inputs are explicit circle-field and mixed-jet errors. -/
theorem nonlinearForce_differential_uniform_epsilon_error {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k₀ k₁ D a : ℝ} (hk₀ : 0<k₀) (hD : 0≤D) (ha : 0≤a) :
    ∃ P : ℝ,0<P ∧ ∀ p≥P,∀ κ,κ∈Icc k₀ k₁ → ∀ R M δ,0≤R → 0≤M → 0≤δ →
    ∀ F : ℝ → ForceCircleJet,∀ DF : ℝ → X →L[ℝ] ForceCircleJet,
    ∀ A₀ : ℝ → E×E,∀ DA₀ : ℝ → X →L[ℝ] E×E,
    Continuous F → Continuous DF → Continuous A₀ → Continuous DA₀ →
    (∀ θ,‖p • (F θ).2.1-(A₀ θ).1‖≤δ ∧ ‖p • (F θ).2.2-(A₀ θ).2‖≤δ) →
    (∀ v,‖v‖≤1 → ∀ θ,
      ‖p • (DF θ v).2.1-(DA₀ θ v).1‖≤δ ∧ ‖p • (DF θ v).2.2-(DA₀ θ v).2‖≤δ) →
    (∀ θ,‖p • (F θ).2.2‖≤M ∧ ‖(A₀ θ).1‖≤M) →
    (∀ v,‖v‖≤1 → ∀ θ,‖(DA₀ θ v).1‖≤M ∧ ‖p • (DF θ v).2.2‖≤M) →
    (∀ θ,|(F θ).1.1|≤D/p ∧ |(F θ).1.2|≤D/p) →
    (∀ v,‖v‖≤1 → ∀ θ,|(DF θ v).1.1|≤D/p ∧ |(DF θ v).1.2|≤D/p) →
    ‖(p^2) • nonlinearForceDifferential p (κ*p) R (fun _ : X => F) (fun _ : X => DF) 0-
      circleStressDifferential R (fun _ : X => A₀) (fun _ : X => DA₀) 0‖ ≤
        24*Real.pi*R*M*δ+2*Real.pi*R*(Real.exp (-(p*ProjectionCell.concentrationRate κ)))^a := by
  obtain ⟨P,hP,herror⟩ := nonlinearForce_firstVariation_uniform_epsilon_error hk₀ hD ha
  refine ⟨P,hP,?_⟩
  intro p hp κ hκ R M δ hR hM hδ F DF A₀ DA₀ hF hDF hA₀ hDA₀ heF heDF hFM hDFM hval hdval
  have hpp : 0<p := hP.trans_le hp
  have hkp : 0<κ*p := mul_pos (hk₀.trans_le hκ.1) hpp
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  have hv1 : ‖v‖≤1 := hv.le
  have hdF : Continuous (fun θ => DF θ v) := hDF.clm_apply continuous_const
  have hdA : Continuous (fun θ => DA₀ θ v) := hDA₀.clm_apply continuous_const
  have he := herror p hp κ hκ R M δ hR hM hδ
    (fun θ => (F θ).2.1) (fun θ => (F θ).2.2)
    (fun θ => (DF θ v).2.1) (fun θ => (DF θ v).2.2)
    (fun θ => (A₀ θ).1) (fun θ => (A₀ θ).2)
    (fun θ => (DA₀ θ v).1) (fun θ => (DA₀ θ v).2)
    hF.snd.fst hF.snd.snd hdF.snd.fst hdF.snd.snd
    hA₀.fst hA₀.snd hdA.fst hdA.snd
    (fun θ => (heF θ).1) (fun θ => (heF θ).2)
    (fun θ => (heDF v hv1 θ).1) (fun θ => (heDF v hv1 θ).2)
    (fun θ => (hFM θ).1) (fun θ => (hDFM v hv1 θ).1)
    (fun θ => (hDFM v hv1 θ).2) (fun θ => (hFM θ).2)
    (fun θ => (F θ).1.1) (fun θ => (F θ).1.2)
    (fun θ => (DF θ v).1.1) (fun θ => (DF θ v).1.2)
    (fun θ => ⟨(hval θ).1,(hval θ).2,(hdval v hv1 θ).1,(hdval v hv1 θ).2⟩)
  change ‖(p^2) • (nonlinearForceDifferential p (κ*p) R (fun _ : X => F) (fun _ : X => DF) 0 v)-
    circleStressDifferential R (fun _ : X => A₀) (fun _ : X => DA₀) 0 v‖≤_
  rw [circleStressDifferential_apply R A₀ DA₀ hA₀ hDA₀ v]
  unfold nonlinearForceDifferential
  rw [nonlinearForceDifferential_apply hpp hkp R F DF hF hDF v]
  exact he

end RadialPower.ReducedEquations
