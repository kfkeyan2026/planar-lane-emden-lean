import PaperAnnulusProjectionSymmetry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped BigOperators Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary RadialPower.Geometric
open PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane

theorem sums_under_permutation {N:ℕ} (σ:Equiv.Perm (Fin N)) {a b:Fin N→ℝ}
    (h:∀j,b j=a (σ j)):(∑j,b j)=∑j,a j:=by
  simpa only [←h] using Equiv.sum_comp σ a

theorem background_fields_isometric {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (e:E≃ₗᵢ[ℝ]E)
    (he:∀x,x∈D.region↔e x∈D.region) (σ:Equiv.Perm (Fin N)) {k₀ k₁ ρ H Cg m η M Cc p:ℝ}
    {χ:ℝ→ℝ} {K:Set (Fin N→E)}:
    let hb:=D.compact.isBounded.subset subset_closure
    ∀(A:ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
      (κ:Icc k₀ k₁) (ξ ζ:K), (∀i,ζ.val i=e (ξ.val (σ i)))→
      let d:=A.d (κ,ξ)
      let d':=A.d (κ,ζ)
      d'.z=d.z∘σ→∀x∈closure D.region,
      d'.sumU (e x)=d.sumU x ∧ d'.sumV (e x)=d.sumV x ∧
      d'.residualU (e x)=d.residualU x ∧ d'.residualV (e x)=d.residualV x ∧
      d'.potentialU (e x)=d.potentialU x ∧ d'.potentialV (e x)=d.potentialV x:=by
  intro hb A κ ξ ζ hcent d d' hz x hx
  have hp:1<p:=by simpa only [d,A.hdp] using d.hp
  have hq:1<(κ:ℝ)*p:=by simpa only [d,A.hdp,A.hdk] using d.hq
  have hs (y:K):ActualProjectionSpec D.isOpen hb hg p κ hp hq y.val
      (A.d (κ,y)).z (A.d (κ,y)).RU (A.d (κ,y)).RV:=by
    simpa only [A.hdp,A.hdk,A.hdx] using (A.d (κ,y)).hspec
  have hproj:=actual_projections_isometric D hg e he σ hp hq hcent (fun j=>congrFun hz j) (hs ξ) (hs ζ)
  have hcell (i:Fin N):=cells_isometric hp hq e σ hcent (fun j=>congrFun hz j) i x
  have hU:d'.sumU (e x)=d.sumU x:=by
    dsimp only [d',d,ActualLinearBackground.sumU]
    simp only [A.hdp,A.hdk,A.hdx]
    apply sums_under_permutation σ
    exact fun j=>(hproj j).1 hx
  have hV:d'.sumV (e x)=d.sumV x:=by
    dsimp only [d',d,ActualLinearBackground.sumV]
    simp only [A.hdp,A.hdk,A.hdx]
    apply sums_under_permutation σ
    exact fun j=>(hproj j).2 hx
  refine ⟨hU,hV,?_,?_,?_,?_⟩
  · simp only [ActualLinearBackground.residualU,hV]
    dsimp only [d,d']
    simp only [A.hdp,A.hdk,A.hdx]
    congr 1
    apply sums_under_permutation σ
    intro j
    rw [(hcell j).2]
  · simp only [ActualLinearBackground.residualV,hU]
    dsimp only [d,d']
    simp only [A.hdp,A.hdk,A.hdx]
    congr 1
    apply sums_under_permutation σ
    intro j
    rw [(hcell j).1]
  · change d'.p*(d'.sumV (e x))^(d'.p-1)=d.p*(d.sumV x)^(d.p-1)
    rw [hV]
    simp only [d',d,A.hdp]
  · change (d'.κ*d'.p)*(d'.sumU (e x))^(d'.κ*d'.p-1)=(d.κ*d.p)*(d.sumU x)^(d.κ*d.p-1)
    rw [hU]
    simp only [d',d,A.hdp,A.hdk]

end PlanarArxiv.AnnularGreen
