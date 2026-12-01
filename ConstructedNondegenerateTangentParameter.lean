import CorrectionParameterPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

noncomputable section

open Set Filter
open scoped Topology BigOperators BoundedContinuousFunction

namespace RadialPower.TransportCorrection

open NonlinearFixedPoint ProjectedLinear ProjectionWeak

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem total_tangent_isH01Poisson_at_zero_multiplier
    {Ω : Set E} [CompactSpace (closure Ω)] {ι : Type*} [Fintype ι]
    (p : ℝ) (hp : 1 < p)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (a v : ℝ → closure Ω →ᵇ ℝ)
    (Q : ℝ → ι → closure Ω →ᵇ ℝ) (c : ℝ → ι → ℝ)
    (da dv : closure Ω →ᵇ ℝ) (DQ : ι → closure Ω →ᵇ ℝ)
    (dc : ι → ℝ) (t₀ : ℝ)
    (ha : HasDerivAt a da t₀) (hv : HasDerivAt v dv t₀)
    (hQ : ∀ i, HasDerivAt (fun t => Q t i) (DQ i) t₀)
    (hc : ∀ i, HasDerivAt (fun t => c t i) (dc i) t₀)
    (heq : ∀ᶠ t in 𝓝 t₀,
      a t=G (bcfPositivePower p hp (v t)+bcfFiniteSource (Q t) (c t)))
    (hc0 : c t₀=0) :
    IsH01Poisson Ω
      (fun x => p*(max (closedDatumExtension (v t₀) x) 0)^(p-1)*closedDatumExtension dv x+
        ∑ i,dc i*closedDatumExtension (Q t₀ i) x)
      (closedDatumExtension da) := by
  have hda := differentiated_bcf_dirichlet_equation p hp G a v Q c da dv DQ dc t₀
    ha hv hQ hc heq
  have hzero : bcfFiniteSource DQ (c t₀) = 0 := by
    rw [hc0]
    simp [bcfFiniteSource_apply]
  rw [hzero, add_zero] at hda
  let F := bcfPowerCoefficient p hp (v t₀) * dv + bcfFiniteSource (Q t₀) dc
  apply (hG F _ _ ?_ (closedDatumExtension da).continuous.continuousOn).mp
  · intro x
    rw [closedDatumExtension_apply da x x.property, hda]
  · intro x hx
    simp only [F, closedDatumExtension_apply _ x (subset_closure hx),
      BoundedContinuousFunction.add_apply, BoundedContinuousFunction.mul_apply,
      bcfPowerCoefficient_apply, bcfFiniteSource_apply,
      BoundedContinuousFunction.sum_apply, BoundedContinuousFunction.smul_apply,
      smul_eq_mul]

theorem bcf_tangent_pointwise_and_boundary
    {Ω : Set E} (a : ℝ → closure Ω →ᵇ ℝ) (da : closure Ω →ᵇ ℝ) (t₀ : ℝ)
    (ha : HasDerivAt a da t₀)
    (hz : ∀ᶠ t in 𝓝 t₀, EqOn (closedDatumExtension (a t)) (fun _ => 0) (frontier Ω)) :
    (∀ x∈closure Ω, HasDerivAt (fun t => closedDatumExtension (a t) x)
      (closedDatumExtension da x) t₀) ∧
    EqOn (closedDatumExtension da) (fun _ => 0) (frontier Ω) := by
  have hpoint :
      ∀ x ∈ closure Ω,
        HasDerivAt (fun t => closedDatumExtension (a t) x)
          (closedDatumExtension da x) t₀ := by
    intro x hx
    have heval :
        HasDerivAt
          (fun t => (a t) (⟨x, hx⟩ : closure Ω))
          (da (⟨x, hx⟩ : closure Ω)) t₀ := by
      exact
        (BoundedContinuousFunction.evalCLM ℝ
          (⟨x, hx⟩ : closure Ω) :
          (closure Ω →ᵇ ℝ) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t₀ ha
    simpa only [closedDatumExtension_apply _ x hx] using heval
  refine ⟨hpoint, ?_⟩
  intro x hx
  have hconst :
      HasDerivAt (fun t => closedDatumExtension (a t) x) (0 : ℝ) t₀ := by
    apply (hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hz] with t ht
    exact ht hx
  exact (hpoint x (frontier_subset_closure hx)).unique hconst

end RadialPower.TransportCorrection
