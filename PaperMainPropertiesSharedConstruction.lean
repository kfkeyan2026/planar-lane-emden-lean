import PaperMainPropertiesReducedFamily
import PaperCentersSelectedInnerScale
import PaperConstructionSelectedOuter
import PaperConstructionSelectedEnergy
import PaperConstructionSelectedLocalPeaks
import PaperConstructionSelectedFixedPeaks
import PaperConstructionSelectedPrescribedPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- All construction conclusions hold for the already selected actual C1
family and exactly its centers. The change of structure preserves d,z,c
and the two literal fields; it does not select another nonlinear branch. -/
theorem main_properties_shared_construction {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C P₀ Pstart : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2+σ < m) (hρ : 0<ρ) (hH : 0≤H) (hCg : 0≤Cg)
    {K : Set (Fin N→E)} (hK : IsCompact K) (hsub : K⊆admissibleConfigurations N Ω)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0<σ) (hσ2 : σ≤2) (hη : 0<η) (hη1 : η<1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s|≤1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone : ∀s,0 ≤ s → s≤ρ → χ s=1) (hcut : ∀s,3*ρ ≤ s → χ s=0)
    (hCc : 0<Ccorr) (hStart : P₀≤Pstart)
    (A : (p:ℝ)→P₀≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
    (Ξ : (p:ℝ)→P₀≤p→Icc k₀ k₁→K) {ξstar : Fin N→E} (hstar : ξstar∈K)
    (hconv : ∀ε>0,∃Q:ℝ,P₀≤Q ∧ ∀p hp,Q≤p → ∀κ,‖(Ξ p hp κ:Fin N→E)-ξstar‖<ε)
    (hcz : ∀p hp κ j,((A p hp).a (κ,Ξ p hp κ)).c j=0) :
    ∃P : ℝ,Pstart≤P ∧ ∃hP₀P : P₀≤P,
    ∃B : (p:ℝ)→P≤p→ActualReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Ccorr p χ K,
      (∀p hp,(B p hp).d=(A p (hP₀P.trans hp)).d ∧
        (B p hp).z=(A p (hP₀P.trans hp)).z ∧ (B p hp).c=(A p (hP₀P.trans hp)).c ∧
        (∀t x,(B p hp).correctedU t x=((A p (hP₀P.trans hp)).d t).sumU x+
          ((A p (hP₀P.trans hp)).a t).φ x) ∧
        (∀t x,(B p hp).correctedV t x=((A p (hP₀P.trans hp)).d t).sumV x+
          ((A p (hP₀P.trans hp)).a t).ψ x)) ∧
      let Ξ' := fun p hp => Ξ p (hP₀P.trans hp)
      SelectedInnerScale B Ξ' ∧ SelectedOuterLimit B Ξ' ξstar ∧
      SelectedEnergyLimit B Ξ' ξstar ∧ SelectedLocalPeaks B Ξ' ∧
      SelectedFixedLocalPeaks B Ξ' ξstar ∧ SelectedPrescribedLocalPeaks B Ξ' ξstar := by
  classical
  obtain ⟨PB,_hPB,hConvert⟩ := main_properties_same_reduced_family
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hK hsub hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  let P := max Pstart PB
  have hP₀P : P₀≤P := hStart.trans (le_max_left _ _)
  have hex (p:ℝ) (hp:P≤p) := hConvert p ((le_max_right _ _).trans hp) (A p (hP₀P.trans hp))
  choose B hd hz hc hU hV using hex
  let Ξ' := fun p hp => Ξ p (hP₀P.trans hp)
  have hconv' : ∀ε>0,∃Q:ℝ,P≤Q ∧ ∀p hp,Q≤p → ∀κ,‖(Ξ' p hp κ:Fin N→E)-ξstar‖<ε := by
    intro ε hε
    obtain ⟨Q,_hQ,hbound⟩ := hconv ε hε
    refine ⟨max P Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ
    exact hbound p (hP₀P.trans hp) ((le_max_right _ _).trans hpQ) κ
  have hcz' : ∀p hp κ j,(B p hp).c (κ,Ξ' p hp κ) j=0 := by
    intro p hp κ j
    rw [hc p hp]
    rw [←((A p (hP₀P.trans hp)).ha (κ,Ξ' p hp κ)).2.2]
    exact hcz p (hP₀P.trans hp) κ j
  have hinner := actual_selected_inner_scale hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hone hcut hCc hCc.le B Ξ'
  have houter := actual_selected_outer_limit hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk hm hρ hH hCg hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ hnear hCc hCc.le B Ξ' hstar hconv'
  have henergy := actual_selected_energy_limit hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk (by linarith : 2 < m) hρ hH hCg hK hinside hsep hη hCc
    (hχ.of_le (by norm_num)) hnear B Ξ' hinner hconv' hcz'
  have hpeaks := actual_selected_local_peaks hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk (by linarith : 2 < m) hρ hH hCg hη hCc hK hinside hsep B Ξ'
  have hfixed := actual_selected_fixed_local_peaks hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk (by linarith : 2 < m) hρ hH hCg hη hCc hK hinside hsep B Ξ' ξstar hconv'
  have hprescribed := actual_selected_prescribed_local_peaks hΩ hb hg hholder hα₀ hα₀1
    hJ hk₀ hk (by linarith : 2 < m) hρ hH hCg hη hCc hK hinside B Ξ' ξstar hconv'
  refine ⟨P,le_max_left _ _,hP₀P,B,?_,hinner,houter,henergy,hpeaks,hfixed,hprescribed⟩
  exact fun p hp=>⟨hd p hp,hz p hp,hc p hp,hU p hp,hV p hp⟩

end PlanarArxiv.Construction
