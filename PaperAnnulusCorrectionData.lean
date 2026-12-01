import PaperAnnulusBackgroundFields
import PaperAnnulusCoupledTransport

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarPDE.AnnulusNonuniqueness PlanarArxiv.Construction
open RadialPower.NonlinearFixedPoint RadialPower.ProjectedLinear RadialPower.ProjectionCell
local notation "E" => PlanarPDE.Plane

variable {N:ℕ} {D:Domain} {hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {k₀ k₁ ρ H Cg m η M Cc p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
private abbrev hb (D:Domain):=D.compact.isBounded.subset subset_closure

def correctionForcing (d:ActualLinearBackground D.isOpen (hb D) hg k₀ k₁ ρ H Cg Cg m K)
    (z:(closure D.region→ᵇℝ)×(closure D.region→ᵇℝ)): (closure D.region→ᵇℝ)×(closure D.region→ᵇℝ):=
  -d.closedResidual+closedNonlinearPair (hb D) d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z

theorem correctionForcing_values (d:ActualLinearBackground D.isOpen (hb D) hg k₀ k₁ ρ H Cg Cg m K)
    (z:(closure D.region→ᵇℝ)×(closure D.region→ᵇℝ)) (x:closure D.region):
    (correctionForcing d z).1 x= -d.residualU x+RadialPower.Residual.physicalNonlinearRemainder d.p (d.sumV x) (z.2 x) ∧
    (correctionForcing d z).2 x= -d.residualV x+RadialPower.Residual.physicalNonlinearRemainder (d.κ*d.p) (d.sumU x) (z.1 x):=by
  simp only [correctionForcing,ActualLinearBackground.closedResidual,closedNonlinearPair,Prod.fst_add,Prod.snd_add,
    Prod.fst_neg,Prod.snd_neg,BoundedContinuousFunction.add_apply,BoundedContinuousFunction.neg_apply,
    closedContinuousDatum_apply,closedNonlinearRemainder_apply,ActualLinearBackground.closedV,ActualLinearBackground.closedU,and_self]

theorem potential_continuous_pair (d:ActualLinearBackground D.isOpen (hb D) hg k₀ k₁ ρ H Cg Cg m K):
    ContinuousOn d.potentialU (closure D.region) ∧ ContinuousOn d.potentialV (closure D.region):=by
  exact ⟨continuousOn_const.mul (d.sumV_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hp]))),
    continuousOn_const.mul (d.sumU_continuous.rpow_const (fun _ _=>Or.inr (by linarith [d.hq])))⟩

def pullPair (D:Domain) (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region)
    (z:(closure D.region→ᵇℝ)×(closure D.region→ᵇℝ)): (closure D.region→ᵇℝ)×(closure D.region→ᵇℝ):=
  (pullClosed D e he z.1,pullClosed D e he z.2)

theorem pullPair_norm (D:Domain) (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region)
    (z:(closure D.region→ᵇℝ)×(closure D.region→ᵇℝ)):‖pullPair D e he z‖≤‖z‖:=
  max_le_max (pullClosed_norm D e he z.1) (pullClosed_norm D e he z.2)

theorem correctionForcing_transport (A:ActualReducedFamily D.isOpen (hb D) hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (κ:Icc k₀ k₁) (ξ ζ:K) (e:E≃ₗᵢ[ℝ]E) (he:∀x,x∈D.region↔e x∈D.region)
    (σ:Equiv.Perm (Fin N)) (hc:∀i,ζ.val i=e (ξ.val (σ i)))
    (hz:(A.d (κ,ζ)).z=(A.d (κ,ξ)).z∘σ) (z:(closure D.region→ᵇℝ)×(closure D.region→ᵇℝ)):
    let g:=correctionForcing (A.d (κ,ζ)) z
    let f:=correctionForcing (A.d (κ,ξ)) (pullPair D e he z)
    EqOn ((closedDatumExtension g.1)∘e) (closedDatumExtension f.1) (closure D.region) ∧
      EqOn ((closedDatumExtension g.2)∘e) (closedDatumExtension f.2) (closure D.region):=by
  intro g f
  have hh (x:E) (hx:x∈closure D.region):g.1 ⟨e x,symmetry_closure_maps e he hx⟩=f.1 ⟨x,hx⟩ ∧
      g.2 ⟨e x,symmetry_closure_maps e he hx⟩=f.2 ⟨x,hx⟩:=by
    let x':closure D.region:=⟨e x,symmetry_closure_maps e he hx⟩
    obtain ⟨hU,hV,hR,hS,_,_⟩:=background_fields_isometric D hg e he σ A κ ξ ζ hc hz x hx
    obtain ⟨h₁,h₂⟩:=correctionForcing_values (A.d (κ,ζ)) z x'
    obtain ⟨h₃,h₄⟩:=correctionForcing_values (A.d (κ,ξ)) (pullPair D e he z) ⟨x,hx⟩
    dsimp only [g,f]
    rw [h₁,h₂,h₃,h₄]
    dsimp only [x'] at *
    simp only [hU,hV,hR,hS,A.hdp,A.hdk]
    exact ⟨rfl,rfl⟩
  constructor <;> intro x hx <;> simp only [Function.comp_apply,closedDatumExtension_apply _ _ hx,
    closedDatumExtension_apply _ _ (symmetry_closure_maps e he hx)]
  · exact (hh x hx).1
  · exact (hh x hx).2

end PlanarArxiv.AnnularGreen
