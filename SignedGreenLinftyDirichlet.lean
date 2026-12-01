import SignedGreenBoundedDirichletC1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace RadialPower.SignedGreen
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem memLp_top_ae_abs_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : MemLp f ∞ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ∞ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hh : ‖f x‖ₑ ≤ eLpNorm f ∞ μ := by simpa only [eLpNorm_exponent_top] using hx
  have he := ENNReal.toReal_mono hf.2.ne hh
  simpa only [enorm_eq_nnnorm,ENNReal.coe_toReal,coe_nnnorm,Real.norm_eq_abs] using he

/-- Actual L-infinity data supplies its finite essential bound internally. -/
theorem linfty_dirichlet_C1 {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x) :
    ∃ C : ℝ,0<C ∧ ∀ f : E → ℝ, MemLp f ∞ (volume.restrict Ω) →
      ∃ P : E → ℝ,ContDiffOn ℝ 1 P (closure Ω) ∧ IsH01Poisson Ω f P ∧
        EqOn P (fun _=>0) (frontier Ω) ∧
        (∀x∈closure Ω,|P x|+‖fderivWithin ℝ P (closure Ω) x‖ ≤ C*(eLpNorm f ∞ (volume.restrict Ω)).toReal) ∧
        ∀ Q : E → ℝ,IsH01Poisson Ω f Q → Q =ᵐ[volume.restrict Ω] P := by
  obtain ⟨C,hC,hmain⟩ := bounded_forcing_dirichlet_C1 hΩ hb hgraph
  exact ⟨C,hC,fun f hf=>hmain f hf.1 _ ENNReal.toReal_nonneg (memLp_top_ae_abs_bound hf)⟩

end RadialPower.SignedGreen
