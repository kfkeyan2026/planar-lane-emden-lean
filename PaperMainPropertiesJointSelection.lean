import MainPropertiesJointSelection
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperMainPropertiesJointZeros
import PaperFirstCorrectionActualZeroSelection
import PaperUniqueReducedZeroNeighborhood
import PaperUniqueReducedZeroFamilyAPI
import UniqueReducedZeroUniformSelection
import UniqueReducedZeroTransportCutoff

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen LinearInverse ProjectionCell Geometric NonlinearFixedPoint
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Uniform unique-zero selection for the very same actual family whose
ambient C1 estimate and joint parameter continuity were proved in Proposition4.4.
All radii, cutoffs and constants precede p and kappa. -/
theorem main_properties_joint_zero_selection {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hσ:0<σ) (hσ2:σ≤2)
    (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P Ccorr C Cr B b D Ds:ℝ,
      0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P ∧ 0<Ccorr ∧ 0<C ∧ 0<Cr ∧ 0<B ∧ 0<b ∧ 0<D ∧ 0<Ds ∧
      IsCompact (closedBall ξstar R) ∧ Convex ℝ (closedBall ξstar R) ∧
      closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      ContDiff ℝ ∞ χ ∧ (∀s,|χ s|≤1) ∧
      (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧ (∀s,2*ρ ≤ s → χ s=0) ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      ∃A:(p:ℝ)→P≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ
          (closedBall ξstar R),
      ∃Bf:(p:ℝ)→P≤p→ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cr B b p χ
          (closedBall ξstar R),
        (∀p hp,(A p hp).d=(Bf p hp).d ∧ HEq (A p hp).a (Bf p hp).a ∧
          (A p hp).uf=(Bf p hp).uf ∧ (A p hp).vf=(Bf p hp).vf) ∧
        ∀p(hp:P≤p),∃z:Icc k₀ k₁→closedBall ξstar R,Continuous z ∧
          (∀κ,(z κ:Fin N→E)∈ball ξstar R) ∧
          (∀κ,(A p hp).normalizedForce (κ,z κ)=0) ∧
          (∀κ(x:closedBall ξstar R),(A p hp).normalizedForce (κ,x)=0 → x=z κ) ∧
          (∀κ(x:closedBall ξstar R),∃M:(Fin N→E)≃L[ℝ](Fin N→E),
            M.toContinuousLinearMap=fderiv ℝ ((A p hp).ambientForce κ) x) ∧
          ∀κ,‖(z κ:Fin N→E)-ξstar‖≤D*Real.log p/p ∧
            ‖WithLp.toLp 2 (z κ:Fin N→E)-WithLp.toLp 2 ξstar‖≤D*Real.log p/p ∧
            (Bf p hp).F κ (z κ)=0 ∧ ‖(z κ:Fin N→E)-ξstar‖≤Ds/p ∧
            ‖WithLp.toLp 2 (z κ:Fin N→E)-WithLp.toLp 2 ξstar‖≤Ds/p := by
  classical
  obtain ⟨R,δ,hR,hδ,hK,hConv,hint,hsub,hbudget⟩:=
    actual_nondegenerate_compact_neighborhood hΩ hb hg hholder hα₀ hα₀1 ha L hHess
  let K:=closedBall ξstar R
  obtain ⟨ρ,hρ,hinside,hsep,χ,hχinf,hχ2,_hχcompact,hχ01,hχb,hχone,hnear,hχcut,_hχ3⟩:=
    compact_configuration_original_cutoff hΩ hK hsub
  obtain ⟨ζ,hζ,hζabs,hone,hcut⟩:=exists_unique_zero_transport_cutoff hρ
  obtain ⟨H,Cg,P₀,Ccorr,Cr,B,b,C,hH,hCg,hP₀,hCc,hCr,hB,hbpos,hC,hA⟩:=
    main_properties_joint_family_exists hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hK hinside hsep
      hσ hσ2 hη hη1 hηm hχb hχ2 hnear hχone hχcut hζ hζabs hone hcut
  choose A₀ B₀ hd haEq hu hv using hA
  let FF:=(fun p hp=>(A₀ p hp).normalizedForce)
  let FA:=(fun p hp=>(A₀ p hp).ambientForce)
  have hG:∀x∈K,ContDiffAt ℝ 1 (canonicalInteractionGradient hΩ hb hg) x:=
    fun x hx=>canonical_configuration_gradient_contDiffAt hΩ hb hg hholder hα₀ hα₀1 (hsub hx)
  obtain ⟨P₁,D,hP₁P₀,hP₁,hD,hsel⟩:=chosen_family_uniform_unique_zero_selection
    hK hConv hint (canonicalInteractionGradient hΩ hb hg) hG L hHess hcrit
    hδ hbudget hP₀ hC hR FF FA
    (fun p hp=>(A₀ p hp).normalizedForce_continuous)
    (fun p hp κ x=>((A₀ p hp).normalizedForce_eq_ambientForce κ x).symm)
    (fun p hp κ x hx=>(A₀ p hp).ambientForce_contDiffAt κ hx)
    (fun p hp κ=>(A₀ p hp).ambientForce_configurationC1Error κ)
  obtain ⟨P₂,Ds,hP₂P₀,hP₂,hDs,Ξ,hΞ⟩:=actual_refined_family_zero_selection
    hΩ hb hg hholder hα₀ hα₀1 hK hsub hk₀ hP₀ hCr B₀ hint L hHess hcrit
  let P:=max P₁ P₂
  have hPP₁:P₁≤P:=le_max_left _ _
  have hPP₂:P₂≤P:=le_max_right _ _
  have hPP₀:P₀≤P:=hP₁P₀.trans hPP₁
  let A:(p:ℝ)→P≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K:=
    fun p hp=>A₀ p (hPP₀.trans hp)
  let Bf:(p:ℝ)→P≤p→ActualRefinedForceFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cr B b p χ K:=
    fun p hp=>B₀ p (hPP₀.trans hp)
  refine ⟨R,ρ,χ,H,Cg,P,Ccorr,C,Cr,B,b,D,Ds,hR,hρ,hH,hCg,hP₁.trans_le hPP₁,hCc,
    hC,hCr,hB,hbpos,hD,hDs,hK,hConv,hsub,
    hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A,Bf,?_,?_⟩
  · intro p hp
    exact ⟨hd p _,haEq p _,hu p _,hv p _⟩
  · intro p hp
    obtain ⟨z,hz,hzero,huniq,hinv,hrate⟩:=hsel p (hPP₁.trans hp)
    refine ⟨z,hz,fun κ=>(hrate κ).2.2,hzero,huniq,hinv,?_⟩
    intro κ
    let y:=Ξ p (hPP₂.trans hp) κ
    have hy: (Bf p hp).F κ y=0 ∧ ‖(y:Fin N→E)-ξstar‖≤Ds/p ∧
        ‖WithLp.toLp 2 (y:Fin N→E)-WithLp.toLp 2 ξstar‖≤Ds/p:=hΞ p (hPP₂.trans hp) κ
    have hyA:(A p hp).normalizedForce (κ,y)=0:=
      (main_properties_joint_zero_iff (A p hp) (Bf p hp) (hu p _) (hv p _)
        hk₀ hbpos κ y).mpr hy.1
    have heq:y=z κ:=huniq κ y hyA
    rw [heq] at hy
    exact ⟨(hrate κ).1,(hrate κ).2.1,hy⟩

end PlanarArxiv.Construction
