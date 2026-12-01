import PaperAnnulusMatchingSymmetry
import PaperActualReducedFamilyData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary RadialPower.Matching RadialPower.ReducedEquations
open PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane

/-- Uniform covariance of the actual parameters already present in any
chosen reduced family. The unit-tube uniqueness is supplied by 3.11. -/
theorem reduced_family_matched_parameters {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁) {K:Set (Fin N→E)} (hK:IsCompact K)
    (hsub:K⊆admissibleConfigurations N D.region):
    let hb:=D.compact.isBounded.subset subset_closure
    ∃P>0,∀p≥P,∀ (ρ H Cg m η M Cc:ℝ) (χ:ℝ→ℝ)
      (A:ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
      (κ:Icc k₀ k₁) (ξ ζ:K) (e:E≃ₗᵢ[ℝ]E) (σ:Equiv.Perm (Fin N)),
      (∀x,x∈D.region ↔ e x∈D.region)→(∀i,ζ.val i=e (ξ.val (σ i)))→
      (A.d (κ,ζ)).z=(A.d (κ,ξ)).z∘σ:=by
  intro hb
  obtain ⟨U,P,C,_hU,hKU,_hUc,hP,_hC,hmain⟩:=actual_full_matching D.isOpen hb hg hk₀ hk hK hsub
  refine ⟨P,hP,?_⟩
  intro p hp ρ H Cg m η M Cc χ A κ ξ ζ e σ he hζ
  obtain ⟨_hp₁,_hq₁,z,_hz,hzspec⟩:=hmain p κ hp κ.property
  have hactual (y:K):matchingSystem p κ (canonicalRobin D.isOpen hb hg)
      (fun a b=>canonicalGreen D.isOpen hb hg (a,b)) y.val (A.d (κ,y)).z=0:=by
    simpa only [A.hdp,A.hdk,A.hdx] using (A.d (κ,y)).hmatch
  have hun:=(hzspec ζ.val (hKU ζ.property)).2.2.2.2.2
  have hid:=hun _ (A.htube (κ,ζ)).le (hactual ζ)
  apply actual_matched_parameters_equivariant D hg e he σ ξ.val (hsub ξ.property).1 p κ
    (A.d (κ,ξ)).z (A.d (κ,ζ)).z (A.htube (κ,ξ)).le (hactual ξ)
  rw [←funext hζ]
  intro w hw hzero
  exact (hun w hw hzero).trans hid.symm

end PlanarArxiv.AnnularGreen
