import ConstructedNondegenerateMatrix
import ConstructedNondegenerateDifferentialBuilder
import PaperNonlinearActualCorrection
import PaperSharpEquationBridge
import PaperClosedDirichletGraph
import PaperContinuousDirichletRegularity
import PaperCorrectionActualFamilyGerm
import PaperCorrectionParameterPoissonRadiusTransfer
import PaperTransportCorrectionDifferentialData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  Residual ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Retain the actual background derivatives as well as the correction
derivatives in the genuine transport-data construction. Construct the actual transport data from the donor family on a full
configuration neighborhood. All weak equations use the original-radius
background, while all ordinary derivatives remain those of the one
given ambient family. The zero-moment germ is proved from the actual
nonlinear corrections, rather than supplied as a differentiated constraint. -/
theorem construct_nondegenerate_differential_data_with_background {N : ℕ} {Ω : Set E}
    {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x}
    {k₀ k₁ m ρ H Cg Cr ρg Hg Cgg Crg η C : ℝ}
    {K Kplus U : Set (Fin N → E)} {χ : ℝ → ℝ}
    (d₀ : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (dp : Kplus → ActualLinearBackground hΩ hb hgraph k₀ k₁ ρg Hg Cgg Crg m Kplus)
    (hdp : ∀ β, (dp β).p=d₀.p) (hdk : ∀ β, (dp β).κ=d₀.κ)
    (hdx : ∀ β, (dp β).ξ=β)
    (htube : ∀ β, ‖(dp β).z-leadingConfiguration d₀.κ (canonicalRobin hΩ hb hgraph)
      (fun x y => canonicalGreen hΩ hb hgraph (x,y)) β‖ ≤ 1)
    (a : ∀ β, ActualNonlinearCorrection (dp β) χ η C)
    (a₀ : ActualNonlinearCorrection d₀ χ η C)
    (ξ : Kplus) (hξ : (ξ : Fin N → E)=d₀.ξ) (hξint : (ξ : Fin N → E) ∈ interior Kplus)
    (hzbase : (dp ξ).z=d₀.z)
    (hUbase : EqOn (dp ξ).sumU d₀.sumU (closure Ω))
    (hVbase : EqOn (dp ξ).sumV d₀.sumV (closure Ω))
    (hφbase : (a ξ).φ=a₀.φ) (hψbase : (a ξ).ψ=a₀.ψ) (hcbase : (a ξ).c=a₀.c)
    (Za : (Fin N → E) → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (Fin N × Fin 2 → ℝ))
    (hZa : ∀ β : Kplus, (a β).φ=closedDatumExtension (Za β).1.1 ∧
      (a β).ψ=closedDatumExtension (Za β).1.2 ∧ (a β).c=(Za β).2)
    (B : (Fin N → E) → (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
    (Q : (Fin N → E) → (Fin N × Fin 2) → closure Ω →ᵇ ℝ)
    (SU SV : (Fin N → E) → closure Ω →ᵇ ℝ)
    (hvalues : ∀ β : Kplus,
      B β=((dp β).closedU,(dp β).closedV) ∧
      (∀ j (x : closure Ω), Q β j x=(dp β).testingWeight χ j x) ∧
      (∀ x : closure Ω, SU β x=∑ j,
        (max (matchedCellV (dp β).p (dp β).κ (dp β).hp (dp β).hq (dp β).ξ (dp β).z j x) 0)^(dp β).p) ∧
      (∀ x : closure Ω, SV β x=∑ j,
        (max (matchedCellU (dp β).p (dp β).κ (dp β).hp (dp β).hq (dp β).ξ (dp β).z j x) 0)^((dp β).κ*(dp β).p)))
    (Zm : (Fin N → E) → Fin N → ℝ×ℝ)
    (RU RV : (Fin N → E) → Fin N → E → ℝ)
    (hU : IsOpen U) (hξU : (ξ : Fin N → E) ∈ U)
    (hunique : ∀ β ∈ U, ∀ y : Fin N → ℝ×ℝ,
      ‖y-leadingConfiguration d₀.κ (canonicalRobin hΩ hb hgraph)
        (fun x y => canonicalGreen hΩ hb hgraph (x,y)) β‖ ≤ 1 →
      matchingSystem d₀.p d₀.κ (canonicalRobin hΩ hb hgraph)
        (fun x y => canonicalGreen hΩ hb hgraph (x,y)) β y=0 → y=Zm β)
    (hspec : ∀ β ∈ U, ActualProjectionSpec hΩ hb hgraph d₀.p d₀.κ d₀.hp d₀.hq β (Zm β) (RU β) (RV β))
    (i : Fin N) (k : Fin 2)
    (hDZ : HasDerivAt (fun t : ℝ => Za (ξ+t • configurationCoordinateDirection i k))
      (fderiv ℝ Za ξ (configurationCoordinateDirection i k)) 0)
    (hDB : HasDerivAt (fun t : ℝ => B (ξ+t • configurationCoordinateDirection i k))
      (fderiv ℝ B ξ (configurationCoordinateDirection i k)) 0)
    (hDQ : HasDerivAt (fun t : ℝ => Q (ξ+t • configurationCoordinateDirection i k))
      (fderiv ℝ Q ξ (configurationCoordinateDirection i k)) 0)
    (hDSU : HasDerivAt (fun t : ℝ => SU (ξ+t • configurationCoordinateDirection i k))
      (fderiv ℝ SU ξ (configurationCoordinateDirection i k)) 0)
    (hDSV : HasDerivAt (fun t : ℝ => SV (ξ+t • configurationCoordinateDirection i k))
      (fderiv ℝ SV ξ (configurationCoordinateDirection i k)) 0)
    (hPu : let DZ := fderiv ℝ Za ξ (configurationCoordinateDirection i k)
      let DB := fderiv ℝ B ξ (configurationCoordinateDirection i k)
      let DQ := fderiv ℝ Q ξ (configurationCoordinateDirection i k)
      let DSU := fderiv ℝ SU ξ (configurationCoordinateDirection i k)
      IsH01Poisson Ω (fun x => (dp ξ).p*(max ((dp ξ).sumV x+(a ξ).ψ x) 0)^((dp ξ).p-1)*
        (closedDatumExtension DZ.1.2 x+closedDatumExtension DB.2 x)+
        ∑ j,DZ.2 j*(dp ξ).testingWeight χ j x+∑ j,(a ξ).c j*closedDatumExtension (DQ j) x-
        closedDatumExtension DSU x) (closedDatumExtension DZ.1.1))
    (hPv : let DZ := fderiv ℝ Za ξ (configurationCoordinateDirection i k)
      let DB := fderiv ℝ B ξ (configurationCoordinateDirection i k)
      let DQ := fderiv ℝ Q ξ (configurationCoordinateDirection i k)
      let DSV := fderiv ℝ SV ξ (configurationCoordinateDirection i k)
      IsH01Poisson Ω (fun x => ((dp ξ).κ*(dp ξ).p)*
        (max ((dp ξ).sumU x+(a ξ).φ x) 0)^((dp ξ).κ*(dp ξ).p-1)*
        (closedDatumExtension DZ.1.1 x+closedDatumExtension DB.1 x)+
        ∑ j,DZ.2 j*(dp ξ).testingWeight χ j x+∑ j,(a ξ).c j*closedDatumExtension (DQ j) x-
        closedDatumExtension DSV x) (closedDatumExtension DZ.1.2)) :
    ∃ D : ActualTransportDifferentialData d₀ χ a₀ i k,
      D.w=(fun t => (Za (ξ+t • configurationCoordinateDirection i k)).1) ∧
      D.dw=(fderiv ℝ Za ξ (configurationCoordinateDirection i k)).1 ∧
      D.c=(fun t => (Za (ξ+t • configurationCoordinateDirection i k)).2) ∧
      D.dc=(fderiv ℝ Za ξ (configurationCoordinateDirection i k)).2 ∧
      D.Z=Zm ∧ D.RU=RU ∧ D.RV=RV ∧
      D.BU=(fun t => (B (ξ+t • configurationCoordinateDirection i k)).1) ∧
      D.BV=(fun t => (B (ξ+t • configurationCoordinateDirection i k)).2) ∧
      D.DBU=(fderiv ℝ B ξ (configurationCoordinateDirection i k)).1 ∧
      D.DBV=(fderiv ℝ B ξ (configurationCoordinateDirection i k)).2 := by
  classical
  let γ : ℝ → Fin N → E := fun t => ξ+t • configurationCoordinateDirection i k
  let DZ := fderiv ℝ Za ξ (configurationCoordinateDirection i k)
  let DB := fderiv ℝ B ξ (configurationCoordinateDirection i k)
  let DQ := fderiv ℝ Q ξ (configurationCoordinateDirection i k)
  let DSU := fderiv ℝ SU ξ (configurationCoordinateDirection i k)
  let DSV := fderiv ℝ SV ξ (configurationCoordinateDirection i k)
  have hγ : ContinuousAt γ 0 := continuous_const.continuousAt.add
    (continuous_id.continuousAt.smul continuous_const.continuousAt)
  have hγ₀ : γ 0=(ξ : Fin N → E) := by simp [γ]
  have hgerm := actual_family_canonical_data_germ d₀.hp d₀.hq χ dp hdp hdk hdx htube
    B Q SU SV hvalues Zm RU RV hU hunique hspec hξint hξU
  have hcurve := canonical_bcf_data_germ_along_curve hgerm hγ hγ₀
  have hφ₀ : a₀.φ=closedDatumExtension (Za (γ 0)).1.1 := by
    rw [hγ₀,← hφbase]
    exact (hZa ξ).1
  have hψ₀ : a₀.ψ=closedDatumExtension (Za (γ 0)).1.2 := by
    rw [hγ₀,← hψbase]
    exact (hZa ξ).2.1
  have hz₀ : d₀.z=Zm d₀.ξ := hunique d₀.ξ (hξ ▸ hξU) d₀.z
    (by simpa only [hzbase,hξ] using htube ξ) d₀.hmatch
  obtain ⟨_,heU,heV⟩ := actual_canonical_projection_identity d₀ (Zm d₀.ξ)
    (RU d₀.ξ) (RV d₀.ξ)
    (by simpa only [hzbase,hξ] using htube ξ)
    (hunique d₀.ξ (hξ ▸ hξU)) (hspec d₀.ξ (hξ ▸ hξU))
  obtain ⟨hPoU,hPoV⟩ := ordinary_parameter_poisson_transfer_background (dp ξ) d₀
    (hdp ξ) (hdk ξ) ((hdx ξ).trans hξ) hzbase hUbase hVbase (a ξ) a₀
    hφbase hψbase hcbase
    (closedDatumExtension DZ.1.1) (closedDatumExtension DZ.1.2)
    (closedDatumExtension DB.1) (closedDatumExtension DB.2)
    (closedDatumExtension DSU) (closedDatumExtension DSV)
    (fun j => closedDatumExtension (DQ j)) DZ.2 hPu hPv
  have hzero : ∀ᶠ t in 𝓝 (0:ℝ),
      bcfFiniteMoment (closedIntegralCLM hΩ hb) (Q (γ t)) (Za (γ t)).1=0 := by
    have hγK : ∀ᶠ t in 𝓝 (0:ℝ), γ t ∈ interior Kplus := by
      apply hγ.tendsto.eventually
      change interior Kplus ∈ 𝓝 (γ 0)
      rw [hγ₀]
      exact isOpen_interior.mem_nhds hξint
    filter_upwards [hγK] with t ht
    let β : Kplus := ⟨γ t,interior_subset ht⟩
    change finiteClosedOrthogonality hΩ hb (Q (γ t)) (Za (γ t)).1=0
    funext j
    rw [finiteClosedOrthogonality_apply]
    calc
      _ = ∫ x in Ω,(dp β).testingWeight χ j x*((a β).φ x+(a β).ψ x) := by
        apply integral_congr_ae
        filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hxΩ
        rw [closedDatumExtension_apply (Q (γ t) j) x (subset_closure hxΩ)]
        rw [(hvalues β).2.1 j ⟨x,subset_closure hxΩ⟩]
        rw [(hZa β).1,(hZa β).2.1]
      _ = 0 := (a β).horth j
  let D : ActualTransportDifferentialData d₀ χ a₀ i k := {
    w := fun t => (Za (γ t)).1
    dw := DZ.1
    Q := fun t => Q (γ t)
    DQ := DQ
    c := fun t => (Za (γ t)).2
    dc := DZ.2
    SU := fun t => SU (γ t)
    SV := fun t => SV (γ t)
    BU := fun t => (B (γ t)).1
    BV := fun t => (B (γ t)).2
    DSU := DSU
    DSV := DSV
    DBU := DB.1
    DBV := DB.2
    Z := Zm
    RU := RU
    RV := RV
    hw := (ContinuousLinearMap.fst ℝ ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
      (Fin N × Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDZ
    hQ := fun j => (ContinuousLinearMap.proj j :
      (Fin N × Fin 2 → closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDQ
    hc := (ContinuousLinearMap.snd ℝ ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ))
      (Fin N × Fin 2 → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDZ
    hc₀ := by rw [hγ₀,← (hZa ξ).2.2,hcbase]
    hSU := hDSU
    hSV := hDSV
    hBU := (ContinuousLinearMap.fst ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDB
    hBV := (ContinuousLinearMap.snd ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hDB
    hφ := hφ₀
    hψ := hψ₀
    hZ := hz₀.symm
    hUbase := fun x hxΩ => (heU (subset_closure hxΩ)).symm
    hVbase := fun x hxΩ => (heV (subset_closure hxΩ)).symm
    hspec := by simpa only [γ,hξ] using hcurve.mono (fun _ ht => ht.1)
    hvalues := by simpa only [γ,hξ] using hcurve.mono (fun _ ht => ht.2.1)
    hQliteral := by
      filter_upwards [hcurve] with t ht
      intro j x hxΩ
      rw [closedDatumExtension_apply (Q (γ t) j) x (subset_closure hxΩ)]
      simpa only [γ,hξ] using (ht.2.2 j ⟨x,subset_closure hxΩ⟩).symm
    hzero := hzero
    hordinaryU := by
      apply isH01Poisson_source_congr hΩ hPoU
      intro x hxΩ
      dsimp only [ActualLinearBackground.sharpPotentialU]
      rw [hψ₀]
    hordinaryV := by
      apply isH01Poisson_source_congr hΩ hPoV
      intro x hxΩ
      dsimp only [ActualLinearBackground.sharpPotentialV]
      rw [hφ₀] }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end PlanarArxiv.Construction
