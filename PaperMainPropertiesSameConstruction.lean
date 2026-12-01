import PaperMainPropertiesOriginalStatement
import PaperMainPropertiesSharedConstruction
import PaperMainPropertiesFixedPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ReducedEquations IndividualPeaks
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Theorem 1.4 together with all construction profiles on one identical
family. The ordered peaks are the same attained maxima on fixed balls
about the limiting centers, with both their refined positions and the
leading logarithmic heights from Theorem 1.3. -/
def SameConstructionMainProperties {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (k₀ k₁ m η : ℝ) (ξstar : Fin N→E) (L : (Fin N→E)≃L[ℝ](Fin N→E)) : Prop :=
  ∃R ρ H Cg Ccorr Cforce P ρs cI Cloc Csingle c : ℝ,∃χ:ℝ→ℝ,
    0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<Ccorr ∧ 0<Cforce ∧ 0<P ∧
    0<ρs ∧ ρs≤ρ/2 ∧ 0<cI ∧ 0<Cloc ∧ 0<Csingle ∧ 0<c ∧
    IsCompact (closedBall ξstar R) ∧ closedBall ξstar R⊆admissibleConfigurations N Ω ∧
    ∃A : (p:ℝ)→P≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ
      (closedBall ξstar R),
    ∃B : (p:ℝ)→P≤p→ActualReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Ccorr p χ
      (closedBall ξstar R),
    ∃Ξ : (p:ℝ)→P≤p→Icc k₀ k₁→closedBall ξstar R,
      (∀p hp,Continuous (Ξ p hp)) ∧
      (∀p hp,(B p hp).d=(A p hp).d ∧ (B p hp).z=(A p hp).z ∧ (B p hp).c=(A p hp).c ∧
        (∀t x,(B p hp).correctedU t x=((A p hp).d t).sumU x+((A p hp).a t).φ x) ∧
        (∀t x,(B p hp).correctedV t x=((A p hp).d t).sumV x+((A p hp).a t).ψ x)) ∧
      SelectedInnerScale B Ξ ∧ SelectedOuterLimit B Ξ ξstar ∧ SelectedEnergyLimit B Ξ ξstar ∧
      SelectedLocalPeaks B Ξ ∧ SelectedFixedLocalPeaks B Ξ ξstar ∧
      SelectedPrescribedLocalPeaks B Ξ ξstar ∧
      (∀p hp κ,ActualMainProperties (A p hp) κ (Ξ p hp κ) ξstar L ρs cI Cloc Csingle c) ∧
      ∃r Q Cheight : ℝ,0<r ∧ r≤ρs/2 ∧ P≤Q ∧ 0<Cheight ∧
        (∀i,ball (ξstar i) (2*r)⊆Ω) ∧
        (∀i j,i≠j→Disjoint (ball (ξstar i) (2*r)) (ball (ξstar j) (2*r))) ∧
        ∀p hp,Q≤p → ∀κ:Icc k₀ k₁,
        let loc := ξstar+(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
          L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar)
        ∃xU xV : Fin N→E,
          (∀i,CoreLocalPeak ((B p hp).correctedU (κ,Ξ p hp κ)) (ξstar i) r (xU i) ∧
            CoreLocalPeak ((B p hp).correctedV (κ,Ξ p hp κ)) (ξstar i) r (xV i)) ∧
          ‖xU-loc‖≤Cloc/p^2 ∧ ‖xV-loc‖≤Cloc/p^2 ∧
          ‖WithLp.toLp 2 xU-WithLp.toLp 2 loc‖≤Cloc/p^2 ∧
          ‖WithLp.toLp 2 xV-WithLp.toLp 2 loc‖≤Cloc/p^2 ∧
          (N=1 → ‖(Ξ p hp κ:Fin N→E)-ξstar‖≤Csingle*p*Real.exp (-c*p) ∧
            ‖xU-ξstar‖≤Csingle*p*Real.exp (-c*p) ∧
            ‖xV-ξstar‖≤Csingle*p*Real.exp (-c*p)) ∧
          ∀i,|(B p hp).correctedU (κ,Ξ p hp κ) (xU i)-
              Real.exp (1/(1+(κ:ℝ)))*(1-Real.log p/((κ:ℝ)*p))|+
            |(B p hp).correctedV (κ,Ξ p hp κ) (xV i)-
              Real.exp ((κ:ℝ)/(1+(κ:ℝ)))*(1-Real.log p/p)|≤Cheight/p

theorem original_main_properties_same_construction_with_parameters {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (hconn:IsPreconnected Ω)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hσ:0<σ) (hσ2:σ≤2)
    (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    SameConstructionMainProperties hΩ hb hg k₀ k₁ m η ξstar L := by
  classical
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,hK,hsub,
    _hConv,hχinf,hχ01,hone,hcut,hnear,hinside,hsep,A,Ξ,hΞ,hcz,hconv,
    Pmain,ρs,cI,Cloc,Csingle,c,hP₀main,hPmain,hρs,hρsρ,hcI,hCloc,hCsingle,hc,hProps⟩ :=
    original_main_properties_with_parameters hΩ hb hg hholder hα₀ hα₀1 hconn
      hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit
  have hχb : ∀s,|χ s|≤1 := fun s=>by rw [abs_of_nonneg (hχ01 s).1];exact (hχ01 s).2
  have hχ : ContDiff ℝ 2 χ := hχinf.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  obtain ⟨P,hMainP,hP₀P,B,hB,hInner,hOuter,hEnergy,hLocal,hFixed,hPrescribed⟩ :=
    main_properties_shared_construction hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le
      hK hsub hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hone
      (fun s hs=>hcut s (by linarith)) hCc hP₀main A Ξ (mem_closedBall_self hR.le) hconv hcz
  let A' := fun p hp => A p (hP₀P.trans hp)
  let Ξ' := fun p hp => Ξ p (hP₀P.trans hp)
  have hmain : ∀p hp κ,ActualMainProperties (A' p hp) κ (Ξ' p hp κ) ξstar L ρs cI Cloc Csingle c :=
    fun p hp κ=>hProps p (hP₀P.trans hp) (hMainP.trans hp) κ
  have hconv' : ∀ε>0,∃Q:ℝ,P≤Q ∧ ∀p hp,Q≤p → ∀κ,‖(Ξ' p hp κ:Fin N→E)-ξstar‖<ε := by
    intro ε hε
    obtain ⟨Q,_hQ,hbound⟩ := hconv ε hε
    refine ⟨max P Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ
    exact hbound p (hP₀P.trans hp) ((le_max_right _ _).trans hpQ) κ
  have hpeakall (p:ℝ) (hp:P≤p) (κ:Icc k₀ k₁) := (hmain p hp κ).2.2.2.2.2.2.2
  choose xU xV hphysical hxU hxV hxUe hxVe hsingle using hpeakall
  have hphysicalB : ∀p hp κ i,
      PhysicalCorePeak ((B p hp).correctedU (κ,Ξ' p hp κ)) ((Ξ' p hp κ:Fin N→E) i) ρs (xU p hp κ i) ∧
      PhysicalCorePeak ((B p hp).correctedV (κ,Ξ' p hp κ)) ((Ξ' p hp κ:Fin N→E) i) ρs (xV p hp κ i) := by
    intro p hp κ i
    have heU := funext ((hB p hp).2.2.2.1 (κ,Ξ' p hp κ))
    have heV := funext ((hB p hp).2.2.2.2 (κ,Ξ' p hp κ))
    simpa only [heU,heV] using hphysical p hp κ i
  let r := ρs/4
  have hr : 0<r := by dsimp [r];positivity
  have hrρ : r≤ρs/2 := by dsimp [r];linarith
  have hsmall : 2*r≤4*ρ := by dsimp [r];linarith
  have hinside' (i:Fin N) : ball (ξstar i) (2*r)⊆Ω :=
    (ball_subset_ball hsmall).trans (hinside ξstar (mem_closedBall_self hR.le) i)
  have hsep' (i j:Fin N) (hij:i≠j) :
      Disjoint (ball (ξstar i) (2*r)) (ball (ξstar j) (2*r)) :=
    (hsep ξstar (mem_closedBall_self hR.le) i j hij).mono
      (ball_subset_ball hsmall) (ball_subset_ball hsmall)
  obtain ⟨Q,Cheight,hPQ,hHeight,hFixedSame⟩ := main_properties_same_fixed_peaks
    B Ξ' ξstar xU xV hphysicalB hconv' hPrescribed hρs hr hrρ hinside' hsep'
  refine ⟨R,ρ,H,Cg,Ccorr,Cforce,P,ρs,cI,Cloc,Csingle,c,χ,hR,hρ,hH,hCg,hCc,hCf,
    hPmain.trans_le hMainP,hρs,hρsρ,hcI,hCloc,hCsingle,hc,hK,hsub,A',B,Ξ',
    (fun p hp=>hΞ p (hP₀P.trans hp)),hB,hInner,hOuter,hEnergy,hLocal,hFixed,hPrescribed,hmain,
    r,Q,Cheight,hr,hrρ,hPQ,hHeight,hinside',hsep',?_⟩
  intro p hp hpQ κ loc
  refine ⟨xU p hp κ,xV p hp κ,?_,hxU p hp κ,hxV p hp κ,hxUe p hp κ,hxVe p hp κ,
    hsingle p hp κ,?_⟩
  · exact fun i=>⟨(hFixedSame p hp hpQ κ i).1,(hFixedSame p hp hpQ κ i).2.1⟩
  · exact fun i=>(hFixedSame p hp hpQ κ i).2.2

/-- The original nondegenerate configuration and compact positive exponent
ratio interval suffice for the simultaneous Theorems 1.3 and 1.4 family. -/
theorem original_main_properties_same_construction {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (hconn:IsPreconnected Ω)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η:ℝ,2 < m ∧ 0<η ∧ η<1 ∧ SameConstructionMainProperties hΩ hb hg k₀ k₁ m η ξstar L := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩ := construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_main_properties_same_construction_with_parameters
    hΩ hb hg hholder hα₀ hα₀1 hconn hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit⟩

end PlanarArxiv.Construction
