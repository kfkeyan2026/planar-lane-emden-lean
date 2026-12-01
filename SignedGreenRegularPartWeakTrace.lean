import MatchingGreenJointDefinition
import ProjectionPoissonAETransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
open MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem weak_harmonic_congr_ae {Ω : Set E} {u v : E → ℝ}
    (hu : IsWeakHarmonic Ω u) (he : u =ᵐ[volume.restrict Ω] v) : IsWeakHarmonic Ω v := by
  refine ⟨(witnessOfAE hu.1.someWitness he).memW1p,?_⟩
  intro w φ hφ wφ
  exact hu.2 (witnessOfAE w he.symm) φ hφ wφ

/-- The actual canonical regular part inherits the genuine H01 trace of the
variational replacement of every smooth lifting with the correct boundary
values. Pointwise boundary zero alone is never used as a trace theorem. -/
theorem regularPartJoint_actual_weak_trace {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {ξ : E} (hξ : ξ∈Ω) {g : E → ℝ} (hg : ContDiff ℝ 4 g)
    (hdata : EqOn g (fun x=>Real.log (1/‖x-ξ‖)/(2*Real.pi)) (frontier Ω)) :
    IsWeakHarmonic Ω (fun x=>regularPartJoint hΩ hb hgraph (x,ξ)) ∧
      DeGiorgi.MemH01 (fun x=>regularPartJoint hΩ hb hgraph (x,ξ)-g x) Ω := by
  obtain ⟨h,hh,ht,_⟩ := weak_harmonic_replacement_of_contDiff_one hΩ hb
    (hg.of_le (by norm_num))
  obtain ⟨K,hK,hKa,hKb,hKH,_⟩ := finite_C4_classical_harmonic_replacement hΩ hb hgraph hg hh ht
  have he := (greenRegularPart_spec hΩ hb hgraph ξ hξ).2.2.2.1 K
    hK.continuousOn hKH (hKb.trans hdata)
  have hae : (fun x=>regularPartJoint hΩ hb hgraph (x,ξ)) =ᵐ[volume.restrict Ω] h := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet,hKa] with x hx hxa
    rw [regularPartJoint_eq_greenRegularPart hΩ hb hgraph hξ,he (subset_closure hx),hxa]
  refine ⟨weak_harmonic_congr_ae hh hae.symm,memH01_of_ae ht ?_⟩
  filter_upwards [hae] with x hx
  rw [hx]

end RadialPower.SignedGreen
