import PaperMorseForceGramContinuity
import PaperMorseVanishingProduct

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.ProjectedLinear RadialPower.ReducedEquations
open RadialPower.ProjectionCell GroundStateEnergy
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- At a true multiplier zero, only the ordinary derivative of the
multiplier enters the derivative of the physical stress force. -/
theorem actual_force_gram_derivative {N:ℕ} {Ω:Set E} {ho:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg m η M C p:ℝ}
    {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M C p χ K)
    {G:(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)} {hχ:ContDiff ℝ 2 χ}
    (B:NondegenerateActualFamily A G hχ) (κ:Icc k₀ k₁) (ξ:K)
    (hξ:(ξ:Fin N→E)∈interior K) (hc:(A.a (κ,ξ)).c=0) (hρ:0<ρ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀r,2*ρ≤r→χ r=0)
    (hB:∀y∈K,∀i,ball (y i) (4*ρ)⊆Ω)
    (hsep:∀y∈K,∀i j,i≠j→Disjoint (ball (y i) (4*ρ)) (ball (y j) (4*ρ)))
    (hG:∀i l j,ContinuousAt (fun y:K=>familyForceGram A (κ,y) hχ.continuous i l j) ξ)
    (v:Fin N→E) (i:Fin N) (j:Fin 2):
    let t:=fderiv ℝ (B.T κ) ξ v
    (fderiv ℝ (A.ambientForce κ) ξ v) i j=
      -(p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ))*
        ∑l:Fin 2,t.2 (i,l)*familyForceGram A (κ,ξ) hχ.continuous i l j:=by
  intro t
  let dir:=fun s:ℝ=>(ξ:Fin N→E)+s • v
  obtain ⟨g,hg₀,hcont,heq⟩:=interior_line_germ ξ hξ v
  let F:=fun s=>(A.ambientForce κ (dir s)) i j
  let c:=fun l s=>(B.T κ (dir s)).2 (i,l)
  let w:=fun l s=>familyForceGram A (κ,g s) hχ.continuous i l j
  let nrm:=p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ)
  have hdir:HasDerivAt dir v 0:=by simpa [dir] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add (ξ:Fin N→E)
  have ht:HasDerivAt (fun s=>B.T κ (dir s)) t 0:=(B.tangent κ ξ hξ hc v).1
  have hdc l:HasDerivAt (c l) (t.2 (i,l)) 0:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin N×Fin 2=>ℝ) (i,l)).hasFDerivAt.comp_hasDerivAt 0 ht.snd
  have hzero l:c l 0=0:=by
    simp only [c,dir,zero_smul,add_zero,(B.total_eq κ ξ).2,hc,Pi.zero_apply]
  have hw l:ContinuousAt (w l) 0:=(hG i l j).comp_of_eq hcont hg₀
  have hprod:HasDerivAt (fun s=> -nrm*∑l:Fin 2,c l s*w l s)
      (-nrm*∑l:Fin 2,t.2 (i,l)*w l 0) 0:=
    (finite_product_derivative_at_zero c w _ hdc hzero hw).const_mul _
  have he:F=ᶠ[𝓝 0]fun s=> -nrm*∑l:Fin 2,c l s*w l s:=by
    filter_upwards [heq] with s h
    change (g s:Fin N→E)=dir s at h
    dsimp only [F,c,w]
    rw [←h,(B.total_eq κ (g s)).2,(A.ha _).2.2]
    exact family_force_gram_identity A κ (g s) hρ (hχ.of_le (by norm_num)) hnear hcut
      (hB _ (g s).property) (hsep _ (g s).property) i j
  have hF₀:=((A.ambientForce_contDiffAt κ ξ.property).differentiableAt (by norm_num)).hasFDerivAt
  have hFline:HasDerivAt (fun s=>A.ambientForce κ (dir s)) (fderiv ℝ (A.ambientForce κ) ξ v) 0:=by
    have hFa:HasFDerivAt (A.ambientForce κ) (fderiv ℝ (A.ambientForce κ) ξ) (dir 0):=by
      simpa only [dir,zero_smul,add_zero] using hF₀
    exact hFa.comp_hasDerivAt 0 hdir
  have hFi:HasDerivAt (fun s=>A.ambientForce κ (dir s) i) (fderiv ℝ (A.ambientForce κ) ξ v i) 0:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin N=>E) i).hasFDerivAt.comp_hasDerivAt 0 hFline
  have hF:HasDerivAt F (fderiv ℝ (A.ambientForce κ) ξ v i j) 0:=
    (EuclideanSpace.proj j:E→L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hFi
  simpa only [w,hg₀] using hF.unique (hprod.congr_of_eventuallyEq he)

end PlanarArxiv.Construction
