import PaperMorseForceSpatialJet
import PaperConstructedNondegenerateMomentIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.ProjectedLinear RadialPower.ReducedEquations
open RadialPower.ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {ho:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
    {k₀ k₁ ρ H Cg m η M C p:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (A:ActualC1ReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M C p χ K)

def familyTestWeight (t:Icc k₀ k₁×K) (hχ:Continuous χ) (i:Fin N×Fin 2):closure Ω →ᵇ ℝ:=
  closedContinuousDatum hb ((A.d t).testingWeight χ i)
    (translationTestingWeight_continuous hχ _ _ _).continuousOn

def familyForceGram (t:Icc k₀ k₁×K) (hχ:Continuous χ) (i:Fin N) (l j:Fin 2):ℝ:=
  closedWeightedIntegralCLM ho hb (familyTestWeight A t hχ (i,l))
    (familySpatialDirection A t (EuclideanSpace.single j 1))

theorem familyForceGram_normalized (t:Icc k₀ k₁×K) (hχ:Continuous χ) (hρ:0<ρ)
    (hcut:∀r,2*ρ≤r→χ r=0) (hB:∀i,ball ((A.d t).ξ i) (4*ρ)⊆Ω) (i:Fin N) (l j:Fin 2):
    let d:=A.d t
    let scale:=d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
    scale*familyForceGram A t hχ i l j=actualNonlinearTranslationGram d χ (A.a t) i l j:=by
  intro d scale
  unfold actualNonlinearTranslationGram
  congr 1
  rw [familyForceGram,closedWeightedIntegralCLM_apply]
  let f:=fun y=>((A.d t).sumU y+(A.a t).φ y)+((A.d t).sumV y+(A.a t).ψ y)
  change _=∫x in ball (d.ξ i) (3*ρ),d.testingWeight χ (i,l) x*coordinatePartial f j x
  calc
    _=∫x in Ω,d.testingWeight χ (i,l) x*coordinatePartial f j x:=by
      apply setIntegral_congr_fun ho.measurableSet
      intro x hx
      dsimp only
      rw [closedDatumExtension_apply _ x (subset_closure hx),closedDatumExtension_apply _ x (subset_closure hx),
        familySpatialDirection_apply A t j hx]
      rfl
    _=_:=testing_domain_integral_eq_ball hρ hB hcut
      (fun b=>Real.exp (-(d.p*concentrationRate d.κ+(d.z b).1))) i l (coordinatePartial f j)

theorem family_force_gram_identity (κ:Icc k₀ k₁) (ξ:K) (hρ:0<ρ)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀r,2*ρ≤r→χ r=0)
    (hB:∀i,ball ((ξ:Fin N→E) i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball ((ξ:Fin N→E) i) (4*ρ)) (ball ((ξ:Fin N→E) j) (4*ρ)))
    (i:Fin N) (j:Fin 2):
    A.ambientForce κ ξ i j= -(p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ))*
      ∑l:Fin 2,A.c (κ,ξ) (i,l)*familyForceGram A (κ,ξ) hχ.continuous i l j:=by
  let t: Icc k₀ k₁×K:=(κ,ξ)
  let d:=A.d t
  let a:=A.a t
  have hx:d.ξ=(ξ:Fin N→E):=A.hdx t
  have hd:∀i,ball (d.ξ i) (4*ρ)⊆Ω:=hx ▸ hB
  have hds:∀i j,i≠j→Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)):=hx ▸ hsep
  let s:=d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
  have hs:s≠0:=(mul_pos (zero_lt_one.trans d.hp) (Real.exp_pos _)).ne'
  have hF:=actual_force_normalized_coordinate hρ hχ hnear hcut hd hds a i j
  have he (l:Fin 2):actualNonlinearTranslationGram d χ a i l j=s*familyForceGram A t hχ.continuous i l j:=
    (familyForceGram_normalized A t hχ.continuous hρ hcut hd i l j).symm
  simp_rw [he,mul_left_comm (a.c _)] at hF
  rw [←Finset.mul_sum,←mul_neg] at hF
  have hf:=mul_left_cancel₀ hs hF
  rw [←A.normalizedForce_eq_ambientForce]
  change (p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ))*
    (nonlinearForce p ((κ:ℝ)*p) _ _ ((ξ:Fin N→E) i) (3*ρ)) j=_
  rw [A.hdp t,A.hdk t,hx] at hf
  rw [hf,(A.ha t).2.2]
  ring

end PlanarArxiv.Construction
