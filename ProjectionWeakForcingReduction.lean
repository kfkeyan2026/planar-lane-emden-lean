import ProjectionNormalFluxRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace BigOperators

namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- Actual integration by parts for a Sobolev vector forcing and any H01
test. The forcing need not have zero trace or compact support. -/
theorem sobolev_forcing_integral_H01 {Ω : Set E} (hΩ : IsOpen Ω)
    {F : E → E} (wF : ∀ j : Fin d, DeGiorgi.MemW1pWitness 2 (fun x => F x j) Ω)
    {φ : E → ℝ} (hφ : DeGiorgi.MemH01 φ Ω)
    (wφ : DeGiorgi.MemW1pWitness 2 φ Ω) :
    (∫ x in Ω, ⟪F x,wφ.weakGrad x⟫_ℝ) =
      -(∫ x in Ω, (∑ j, (wF j).weakGrad x j)*φ x) := by
  have hi (j : Fin d) := weakPartial_integral_H01 hΩ (wF j).memLp
    ((wF j).weakGrad_component_memLp j) ((wF j).isWeakGrad j) hφ wφ
  have hL (j : Fin d) := real_mul_integrable_L2 (wF j).memLp (wφ.weakGrad_component_memLp j)
  have hR (j : Fin d) := real_mul_integrable_L2 ((wF j).weakGrad_component_memLp j) wφ.memLp
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [mul_comm (wφ.weakGrad _ _), Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ => hL j),integral_finsetSum _ (fun j _ => hR j),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => hi j)

/-- The literal sign follows from the weak equation:
`integral A grad(u) grad(phi) = integral F grad(phi) + integral g phi`
has the actual L2 scalar source `g - div(F)`. -/
theorem sobolev_forcing_scalar_reduction {Ω : Set E} (hΩ : IsOpen Ω)
    {A : E → (E →L[ℝ] E)} {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω) {F : E → E} {g : E → ℝ}
    (wF : ∀ j : Fin d, DeGiorgi.MemW1pWitness 2 (fun x => F x j) Ω)
    (hg : MemLp g 2 (volume.restrict Ω))
    (heq : ∀ (φ : E → ℝ), DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        (∫ x in Ω, ⟪F x,wφ.weakGrad x⟫_ℝ) + ∫ x in Ω, g x*φ x) :
    MemLp (fun x => g x-∑ j, (wF j).weakGrad x j) 2 (volume.restrict Ω) ∧
    ∀ (φ : E → ℝ), DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪A x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in Ω, (g x-∑ j, (wF j).weakGrad x j)*φ x := by
  have hdiv : MemLp (fun x => ∑ j, (wF j).weakGrad x j) 2 (volume.restrict Ω) :=
    memLp_finsetSum _ (fun j _ => (wF j).weakGrad_component_memLp j)
  refine ⟨hg.sub hdiv,?_⟩
  intro φ hφ wφ
  rw [heq φ hφ wφ, sobolev_forcing_integral_H01 hΩ wF hφ wφ]
  simp_rw [sub_mul]
  rw [integral_sub (real_mul_integrable_L2 hg wφ.memLp) (real_mul_integrable_L2 hdiv wφ.memLp)]
  ring

end RadialPower.ProjectionBoundaryRegularity
