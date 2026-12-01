import ProjectionRigidForcingJets
import ProjectionRigidBoundary
import ProjectionFiniteBoundaryClassicalEstimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectionBoundaryRegularity
local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem ClassicalHalfBallC2Bound.mono {q : ℝ} {c : V} {r : ℝ} {v : V → ℝ} {N M : ℝ}
    (h : ClassicalHalfBallC2Bound q c r v N) (hNM : N≤M) :
    ClassicalHalfBallC2Bound q c r v M := by
  refine ⟨h.1,fun x hx => (h.2.1 x hx).trans hNM,
    fun i x hx => (h.2.2.1 i x hx).trans hNM,
    fun i j x hx => (h.2.2.2.1 i j x hx).trans hNM,?_,?_,?_⟩
  · intro x hx y hy
    exact (h.2.2.2.2.1 x hx y hy).trans
      (mul_le_mul_of_nonneg_right hNM (Real.rpow_nonneg dist_nonneg _))
  · intro i x hx y hy
    exact (h.2.2.2.2.2.1 i x hx y hy).trans
      (mul_le_mul_of_nonneg_right hNM (Real.rpow_nonneg dist_nonneg _))
  · intro i j x hx y hy
    exact (h.2.2.2.2.2.2 i j x hx y hy).trans
      (mul_le_mul_of_nonneg_right hNM (Real.rpow_nonneg dist_nonneg _))

end RadialPower.ProjectionBoundaryRegularity
namespace RadialPower.ProjectionBoundaryGeometry.Rigid
open RadialPower.ProjectionBoundaryRegularity
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "HalfPlane" => ProjectionBoundaryRegularity.UpperHalfPlane

/-- Arbitrarily oriented finite-C4 charts yield quantitative true classical
half-ball jets from original forcing jets and original W1 energy. The compact
original-coordinate source region and all constants precede the data/solution.
No transformed Sobolev norm is an input. -/
theorem rigid_finite_C4_classical_energy_bound (e : V ≃ₗᵢ[ℝ] V) (a : V)
    {Ω W : Set V} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hW : IsOpen W)
    {ψ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (hψ : ContDiffOn ℝ 4 ψ I)
    {c : ℝ} (hc : c ∈ I)
    (hbase : euclideanGraphLift ψ (coordinatesToPlane (c,0)) ∈ W)
    (hgraph : ∀ y ∈ W,chart e a y ∈ Ω ↔ ψ (y 0)<y 1)
    {q : ℝ} (hq : 2<q) :
    ∃ s>0, ball c s⊆I ∧ ∃ χ : ℝ → ℝ,
      ContDiff ℝ 4 χ ∧ HasCompactSupport χ ∧ EqOn χ ψ (ball c s) ∧ χ c=ψ c ∧
      ∃ R>0,(∀ x∈ball (coordinatesToPlane (c,0)) R,
        x∈euclideanGraphLift χ ⁻¹' ((chart e a) ⁻¹' Ω) ↔ x∈HalfPlane) ∧
      ∃ r>0,r<R ∧ ∃ K : Set V,IsCompact K ∧
        K=(chart e a) '' (euclideanGraphLift χ '' closedBall (coordinatesToPlane (c,0)) R) ∧
      ∃ C>0,∀ f P : V → ℝ,ContDiff ℝ 2 f → ∀ M : ℝ,0≤M →
        (∀ y∈K,∀ n : ℕ,n≤2 → ‖iteratedFDeriv ℝ n f y‖≤M) →
        ProjectionWeak.IsH01Poisson Ω f P → ∀ hw : DeGiorgi.MemW1pWitness 2 P Ω,
        ∃ v : V → ℝ,Continuous v ∧
          (v =ᵐ[volume.restrict (ball (coordinatesToPlane (c,0)) r ∩ HalfPlane)]
            ((P ∘ chart e a) ∘ euclideanGraphLift χ)) ∧
          ClassicalHalfBallC2Bound q (coordinatesToPlane (c,0)) r v (C*(M+w12Size hw)) := by
  obtain ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r,hr,hrR,
    ηb,η,hηb,hηbc,hηbs,hηb1,hη,hηc,hηs,hη1,K,hK,hKe,C,hC,hCb⟩ :=
    finite_C4_uniform_classical_original_energy_bound
      (hΩ.preimage (chart e a).continuous) (chart_preimage_bounded e a hΩb)
      hW hI hψ hc hbase hgraph hq
  refine ⟨s,hs,hsI,χ,hχ,hχc,heq,heqc,R,hR,hlocal,r/128,by positivity,
    by linarith,(chart e a) '' K,hK.image (chart e a).continuous,by rw [hKe],
    2*C,by positivity,?_⟩
  intro f P hf M hM hb hP hw
  have hfb := chart_forcing_jet_bounds e a hf hb
  obtain ⟨_,v,hv,hva,hbound⟩ := hCb (f ∘ chart e a) (P ∘ chart e a)
    hfb.1 M hM hfb.2 (isH01Poisson_comp_chart e a hΩ hP) (pullbackWitness e a hw)
  refine ⟨v,hv,hva,hbound.mono ?_⟩
  have hh := pullbackWitness_w12Size_le e a hw
  have hh' : M+w12Size (pullbackWitness e a hw) ≤ 2*(M+w12Size hw) := by linarith
  nlinarith [mul_le_mul_of_nonneg_left hh' hC.le]

end RadialPower.ProjectionBoundaryGeometry.Rigid
