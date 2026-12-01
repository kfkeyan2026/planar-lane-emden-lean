import ProjectionLaplacianTwoJets
import ProjectionPoissonEnergyNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity

/-- A genuine global C4 lifting with bounded jets produces the actual C2
source and an actual H01 Poisson solution, with all source jets and the full
original-domain energy controlled by the same lifting size. The domain-only
constant is chosen before the lifting, size and ambient set. -/
theorem four_lifting_poisson_uniform_bound {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) :
    ∃ C : ℝ,0 < C ∧ ∀ (f : Plane → ℝ),ContDiff ℝ 4 f →
      ∀ (M : ℝ),0 ≤ M → ∀ (K : Set Plane),Ω ⊆ K →
      (∀ x ∈ K,∀ n : ℕ,n ≤ 4 → ‖iteratedFDeriv ℝ n f x‖ ≤ M) →
      ContDiff ℝ 2 (fun x => -Laplacian.laplacian f x) ∧
      (∀ x ∈ K,∀ n : ℕ,n ≤ 2 →
        ‖iteratedFDeriv ℝ n (fun y => -Laplacian.laplacian f y) x‖ ≤ 2*M) ∧
      ∃ P : Plane → ℝ,IsH01Poisson Ω (fun x => -Laplacian.laplacian f x) P ∧
        (∀ Q : Plane → ℝ,IsH01Poisson Ω (fun x => -Laplacian.laplacian f x) Q →
          P =ᵐ[volume.restrict Ω] Q) ∧
        ∀ w : DeGiorgi.MemW1pWitness 2 P Ω,w12Size w ≤ C*M := by
  obtain ⟨A,hA,hAb⟩ := isH01Poisson_uniform_w12Size_of_source_bound hΩ hΩb
  refine ⟨2*A,by positivity,?_⟩
  intro f hf M hM K hΩK hb
  obtain ⟨hsource,hjet⟩ := negative_laplacian_two_jet_bound hf hM hb
  obtain ⟨P,hP,hunique⟩ := contDiff_two_variational_projection hΩ hΩb
    (hf.of_le (by norm_num))
  refine ⟨hsource,hjet,P,hP,hunique,?_⟩
  intro w
  have hlp := continuous_memLp_two_bounded hΩ hΩb hsource.continuous
  have hs (x : Plane) (hx : x ∈ Ω) : |-Laplacian.laplacian f x| ≤ 2*M := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
      hjet x (hΩK hx) 0 (by omega)
  exact (hAb _ P hlp hP (2*M) (by positivity) hs w).trans_eq (by ring)

end RadialPower.ProjectionWeak
