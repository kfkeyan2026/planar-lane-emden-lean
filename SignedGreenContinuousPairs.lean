import SignedGreenClosureL2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Integration in continuous functions and in the genuine domain L2 space
commutes. The resulting class is identified by the literal pointwise integral. -/
theorem closureToL2_integral_eq_toLp {A F : Type*} [MeasurableSpace A]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F] [CompleteSpace F]
    {μ : Measure A} {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    [CompactSpace (closure Ω)] {K : A → C(closure Ω,F)} (hK : Integrable K μ)
    {g : E → F} (hg : MemLp g 2 (volume.restrict Ω))
    (he : ∀x (hx : x∈Ω),g x=∫y,K y ⟨x,subset_closure hx⟩ ∂μ) :
    (∫y,closureToL2 hΩ hb (K y) ∂μ)=hg.toLp g := by
  rw [(closureToL2 hΩ hb).integral_comp_comm hK]
  apply closureToL2_eq_toLp hΩ hb _ hg
  intro x hx
  rw [he x hx]
  exact (ContinuousMap.evalCLM (R := ℝ) ⟨x,subset_closure hx⟩).integral_comp_comm hK

/-- The Bochner integral of the actual value/gradient classes agrees with the
Sobolev witness of the literal integrated function. -/
theorem integral_continuous_pairs_eq_witnessPair {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    [CompactSpace (closure Ω)] {K : A → C(closure Ω,ℝ)} {G : A → C(closure Ω,E)}
    (hK : Integrable K μ) (hG : Integrable G μ) {u : E → ℝ}
    (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hv : ∀x (hx : x∈Ω),u x=∫y,K y ⟨x,subset_closure hx⟩ ∂μ)
    (hg : ∀x (hx : x∈Ω),w.weakGrad x=∫y,G y ⟨x,subset_closure hx⟩ ∂μ) :
    (∫y,(closureToL2 hΩ hb (K y),closureToL2 hΩ hb (G y)) ∂μ)=witnessPair w := by
  rw [integral_pair ((closureToL2 hΩ hb).integrable_comp hK) ((closureToL2 hΩ hb).integrable_comp hG)]
  apply Prod.ext
  · exact closureToL2_integral_eq_toLp hΩ hb hK w.memLp hv
  · exact closureToL2_integral_eq_toLp hΩ hb hG w.weakGrad_memLp hg

/-- True zero trace survives integration of an integrable continuous family
of genuine H01 functions and their actual weak gradients. -/
theorem memH01_integral_continuous_pairs {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsFiniteMeasure μ] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) [CompactSpace (closure Ω)]
    {K : A → C(closure Ω,ℝ)} {G : A → C(closure Ω,E)}
    (hK : Integrable K μ) (hG : Integrable G μ)
    (hz : ∀ᵐy∂μ,∃v : E → ℝ,DeGiorgi.MemH01 v Ω ∧
      ∃wv : DeGiorgi.MemW1pWitness 2 v Ω,
      (∀x (hx : x∈Ω),v x=K y ⟨x,subset_closure hx⟩) ∧
      (∀x (hx : x∈Ω),wv.weakGrad x=G y ⟨x,subset_closure hx⟩))
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (hv : ∀x (hx : x∈Ω),u x=∫y,K y ⟨x,subset_closure hx⟩ ∂μ)
    (hg : ∀x (hx : x∈Ω),w.weakGrad x=∫y,G y ⟨x,subset_closure hx⟩ ∂μ) :
    DeGiorgi.MemH01 u Ω := by
  apply memH01_of_integral_witnessPairs hΩ w
    (((closureToL2 hΩ hb).integrable_comp hK).prodMk
      ((closureToL2 hΩ hb).integrable_comp hG))
  · filter_upwards [hz] with y hy
    obtain ⟨v,hv,wv,hvv,hvg⟩ := hy
    refine ⟨v,hv,wv,?_⟩
    apply Prod.ext
    · exact (closureToL2_eq_toLp hΩ hb _ wv.memLp hvv).symm
    · exact (closureToL2_eq_toLp hΩ hb _ wv.weakGrad_memLp hvg).symm
  · exact (integral_continuous_pairs_eq_witnessPair hΩ hb hK hG w hv hg).symm

end RadialPower.SignedGreen

