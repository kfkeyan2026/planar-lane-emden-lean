import SignedGreenContinuousPairs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace RadialPower.SignedGreen
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine integral of actual weak harmonic gradients still satisfies all
H01 variational tests. The witness is the derivative of the literal integral. -/
theorem weak_harmonic_integral_continuous_gradient {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    [CompactSpace (closure Ω)] {G : A → C(closure Ω,E)}
    (hG : Integrable G μ)
    (hz : ∀ᵐy∂μ,∃v : E → ℝ,IsWeakHarmonic Ω v ∧
      ∃wv : DeGiorgi.MemW1pWitness 2 v Ω,
      ∀x (hx : x∈Ω),wv.weakGrad x=G y ⟨x,subset_closure hx⟩)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hg : ∀x (hx : x∈Ω),w.weakGrad x=∫y,G y ⟨x,subset_closure hx⟩ ∂μ) :
    IsWeakHarmonic Ω u := by
  have hi := (closureToL2 hΩ hb).integrable_comp hG
  have he : (∫y,closureToL2 hΩ hb (G y) ∂μ)=DeGiorgi.gradLpOfWitness w :=
    closureToL2_integral_eq_toLp hΩ hb hG w.weakGrad_memLp hg
  refine ⟨w.memW1p,?_⟩
  intro w' φ hφ wφ
  rw [← identityCoeff_bilinear,
    DeGiorgi.bilinFormOfCoeff_eq_left hΩ (identityCoeff Ω) w' w wφ,
    identityCoeff_bilinear,← gradient_L2_pairing,← he,real_inner_comm,← integral_inner hi]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with y hy
  obtain ⟨v,hv,wv,hgv⟩ := hy
  rw [closureToL2_eq_toLp hΩ hb _ wv.weakGrad_memLp hgv]
  rw [real_inner_comm]
  change ⟪DeGiorgi.gradLpOfWitness wv,DeGiorgi.gradLpOfWitness wφ⟫_ℝ=0
  rw [gradient_L2_pairing]
  exact hv.2 wv φ hφ wφ

end RadialPower.SignedGreen
