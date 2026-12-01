import TubeModulationPhysicalEquiv
import TubeModulationAnalyticEndgame

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set
open scoped Topology BoundedContinuousFunction
namespace RadialPower.TubeModulation
open ConstructedNondegenerate
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The scaled zero is a unique physical center in a genuine, positive
neighborhood. Each center retains its own scale; uniqueness uses the
actual inverse rescaling norm, not a componentwise surrogate. -/
theorem scaled_modulation_zero_to_physical {N : ℕ} {S : Type*}
    [TopologicalSpace S] {p M r₀ Cw : ℝ} (hp : 0 < p)
    (δ : Fin N → ℝ) (hδ : ∀i,0 < δ i) (hM : 0 < M) (hr₀ : 0 < r₀)
    (ξ₀ : Fin N → E) (O : Set (Fin N → E))
    (I : (S →ᵇ ℝ) →L[ℝ] ℝ)
    (Q : (Fin N → E) → (Fin N×Fin 2) → S →ᵇ ℝ)
    (W : (Fin N → E) → (S →ᵇ ℝ)×(S →ᵇ ℝ))
    (z : (S →ᵇ ℝ)×(S →ᵇ ℝ))
    (hd : ‖z-W ξ₀‖ ≤ r₀/p)
    (hmap : ∀t : Fin N×Fin 2 → ℝ,‖t‖ ≤ M*r₀/p → physicalCenterMap p δ ξ₀ t∈O)
    (hchosen : ∃t : Fin N×Fin 2 → ℝ,
      ‖t‖ ≤ M*‖z-W ξ₀‖ ∧
      modulationMomentMap I z (Q ∘ physicalCenterMap p δ ξ₀)
        (W ∘ physicalCenterMap p δ ξ₀) t=0 ∧
      ‖z-W (physicalCenterMap p δ ξ₀ t)‖ ≤ (1+Cw*M)*‖z-W ξ₀‖ ∧
      ∀s : Fin N×Fin 2 → ℝ,‖s‖ ≤ M*r₀/p →
        modulationMomentMap I z (Q ∘ physicalCenterMap p δ ξ₀)
          (W ∘ physicalCenterMap p δ ξ₀) s=0 → s=t) :
    {β : Fin N → E | ‖(physicalCenterEquiv hp δ hδ).symm (β-ξ₀)‖ ≤ M*r₀/p}∈𝓝 ξ₀ ∧
    ∃ξ : Fin N → E,ξ∈O ∧
      ‖(physicalCenterEquiv hp δ hδ).symm (ξ-ξ₀)‖ ≤ M*‖z-W ξ₀‖ ∧
      (∀i,‖ξ i-ξ₀ i‖ ≤
        (‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖*M)*p*δ i*‖z-W ξ₀‖) ∧
      modulationMomentMap I z Q W ξ=0 ∧
      ‖z-W ξ‖ ≤ (1+Cw*M)*‖z-W ξ₀‖ ∧
      ∀β : Fin N → E,‖(physicalCenterEquiv hp δ hδ).symm (β-ξ₀)‖ ≤ M*r₀/p →
        modulationMomentMap I z Q W β=0 → β=ξ := by
  have hR : 0 < M*r₀/p := div_pos (mul_pos hM hr₀) hp
  refine ⟨physical_scaled_ball_mem_nhds hp δ hδ ξ₀ hR,?_⟩
  obtain ⟨t,ht,hzero,hres,hunique⟩ := hchosen
  have htR : ‖t‖ ≤ M*r₀/p := ht.trans (by
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hd hM.le)
  refine ⟨physicalCenterMap p δ ξ₀ t,hmap t htR,?_,?_,hzero,hres,?_⟩
  · simpa only [physicalCenterMap_scaledInverse] using ht
  · intro i
    have hb := physicalCenterMap_component_bound hp.le (fun j=>(hδ j).le) ξ₀ t i
    have hh := mul_le_mul_of_nonneg_left ht
      (mul_nonneg (mul_nonneg
        (norm_nonneg (nativeConfigurationCoordinates N).toContinuousLinearMap) hp.le) (hδ i).le)
    exact hb.trans (by convert hh using 1; ring)
  · intro β hβ hz
    have hs := hunique ((physicalCenterEquiv hp δ hδ).symm (β-ξ₀)) hβ (by
      change modulationMomentMap I z Q W
        (physicalCenterMap p δ ξ₀ ((physicalCenterEquiv hp δ hδ).symm (β-ξ₀)))=0
      rw [physicalCenterMap_inverse]
      exact hz)
    calc
      β = physicalCenterMap p δ ξ₀ ((physicalCenterEquiv hp δ hδ).symm (β-ξ₀)) :=
        (physicalCenterMap_inverse hp δ hδ ξ₀ β).symm
      _ = physicalCenterMap p δ ξ₀ t := congrArg (physicalCenterMap p δ ξ₀) hs

end RadialPower.TubeModulation
