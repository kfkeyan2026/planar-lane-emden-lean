import PaperAnnulusNonlinearSymmetry
import PaperMainPropertiesReducedFamily
import PaperUniqueReducedZeroFamilyAPI

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.ReducedEquations RadialPower.ProjectionCell
local notation "E" => PlanarPDE.Plane

theorem actual_ambient_equivariance {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α₀ D.region x) (hα₀:0<α₀) (hα₁:α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η Ccorr C:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N D.region)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ₂:σ≤2) (hη:0<η) (hη₁:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hcut:∀s,3*ρ ≤ s→χ s=0):
    let hb:=D.compact.isBounded.subset subset_closure
    ∃P>0,∀p≥P,∀(A:ActualC1ReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η Ccorr C p χ K)
      (κ:Icc k₀ k₁) (ξ ζ:K) (e:E≃ₗᵢ[ℝ]E) (τ:Equiv.Perm (Fin N)),
      (∀x,x∈D.region↔e x∈D.region)→(∀i,ζ.val i=e (ξ.val (τ i)))→
      EqOn ((A.uf κ ζ)∘e) (A.uf κ ξ) (closure D.region) ∧
      EqOn ((A.vf κ ζ)∘e) (A.vf κ ξ) (closure D.region) ∧
      ∀i,A.ambientForce κ ζ i=e (A.ambientForce κ ξ (τ i)):=by
  intro hb
  obtain ⟨PB,hPB,hB⟩:=main_properties_same_reduced_family (Ccorr:=Ccorr) (C:=C) D.isOpen hb hg hholder hα₀ hα₁
    hJ hk₀ hk hm hρ hH hCg hK hsub hinside hsep hσ hσ₂ hη hη₁ hηm hχb hχ hnear hcut
  obtain ⟨PS,hPS,hS⟩:=reduced_corrected_fields_isometric (M:=Ccorr) (Cc:=Ccorr) D hg hholder hα₀ hα₁
    hJ hk₀ hk hm hρ hH hCg hK hsub hinside hsep hσ hσ₂ hη hη₁ hηm hχb hχ hnear hcut
  refine ⟨PB+PS,by positivity,?_⟩
  intro p hp A κ ξ ζ e τ he hc
  obtain ⟨B,_hBd,_hBz,_hBc,hU,hV⟩:=hB p (by linarith) A
  obtain ⟨hu,hv,hF⟩:=hS p (by linarith) B κ ξ ζ e τ he hc
  have hfields (y:K) (x:E) (hx:x∈closure D.region):
      A.uf κ y x=B.correctedU (κ,y) x ∧ A.vf κ y x=B.correctedV (κ,y) x:=
    ⟨((A.hfields κ y).1 hx).trans (hU (κ,y) x).symm,((A.hfields κ y).2 hx).trans (hV (κ,y) x).symm⟩
  have hforce (y:K) (i:Fin N):A.ambientForce κ y i=B.normalizedForce (κ,y) i:=by
    rw [←A.normalizedForce_eq_ambientForce]
    unfold ActualC1ReducedFamily.normalizedForce ActualReducedFamily.normalizedForce ActualReducedFamily.force
    rw [funext (hU (κ,y)),funext (hV (κ,y))]
    rfl
  refine ⟨?_,?_,fun i=>(hforce ζ i).trans ((hF i).trans (congrArg e (hforce ξ (τ i)).symm))⟩
  · intro x hx
    exact (hfields ζ _ (PlanarPDE.AnnulusNonuniqueness.symmetry_closure_maps e he hx)).1.trans
      ((hu hx).trans (hfields ξ x hx).1.symm)
  · intro x hx
    exact (hfields ζ _ (PlanarPDE.AnnulusNonuniqueness.symmetry_closure_maps e he hx)).2.trans
      ((hv hx).trans (hfields ξ x hx).2.symm)

end PlanarArxiv.AnnularGreen
