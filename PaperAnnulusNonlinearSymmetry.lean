import PaperAnnulusProjectedCorrection
import PaperAnnulusStressSymmetry
import PaperTubeUniquenessPolynomial
import PaperReducedFamilyForceData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology NNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry PlanarArxiv.Construction
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ProjectedLinear RadialPower.ProjectionCell
open RadialPower.Matching RadialPower.ReducedEquations
local notation "E" => PlanarPDE.Plane

private theorem small_at_polynomial_radius {k₀ k₁ η c:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁) (hη:0<η)
    (M:ℝ) (hc:0<c):∃P>0,∀p≥P,∀κ∈Icc k₀ k₁,M*(Real.exp (-(p*concentrationRate κ)))^η≤c/p^2:=by
  let B:=max 1 M
  have hB:0<B:=zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨P,hP,h⟩:=actual_concentration_contraction_threshold (M:=1) (D:=B/c) (C₀:=1)
    hk₀ hk hη zero_lt_one (div_nonneg hB.le hc.le) zero_lt_one
  refine ⟨P,hP,?_⟩
  intro p hp κ hκ
  obtain ⟨hε,_,hsmall⟩:=h p κ hp hκ
  have hbound:=mul_le_mul_of_nonneg_left hsmall hc.le
  have he:c*(B/c*p^2*(Real.exp (-(p*concentrationRate κ)))^η)=B*(Real.exp (-(p*concentrationRate κ)))^η*p^2:=by
    field_simp
  rw [he] at hbound
  apply (le_div_iff₀ (sq_pos_of_pos (hP.trans_le hp))).mpr
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 M) hε.le) (sq_nonneg p)).trans
    (hbound.trans (by linarith))

theorem reduced_corrected_fields_isometric {N:ℕ} (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α₀ D.region x) (hα₀:0<α₀) (hα₁:α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η M Cc:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    {K:Set (Fin N→E)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N D.region)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ₂:σ≤2) (hη:0<η) (hη₁:η<1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hcut:∀s,3*ρ ≤ s→χ s=0):
    let hb:=D.compact.isBounded.subset subset_closure
    ∃P>0,∀p≥P,∀(A:ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
      (κ:Icc k₀ k₁) (ξ ζ:K) (e:E≃ₗᵢ[ℝ]E) (τ:Equiv.Perm (Fin N)),
      (∀x,x∈D.region↔e x∈D.region)→(∀i,ζ.val i=e (ξ.val (τ i)))→
      EqOn ((A.correctedU (κ,ζ))∘e) (A.correctedU (κ,ξ)) (closure D.region) ∧
      EqOn ((A.correctedV (κ,ζ))∘e) (A.correctedV (κ,ξ)) (closure D.region) ∧
      (∀i,A.normalizedForce (κ,ζ) i=e (A.normalizedForce (κ,ξ) (τ i))):=by
  intro hb
  obtain ⟨P₁,hP₁,hmatch⟩:=reduced_family_matched_parameters D hg hk₀ hk hK hsub
  obtain ⟨P₂,c,hP₂,hc,huniq⟩:=actual_background_polynomial_nonlinear_uniqueness
    (Ccorr:=max (2*M) Cc) D.isOpen hb hg hholder hα₀ hα₁ hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep
    hσ hσ₂ hη hη₁ hηm hχb hχ hnear hcut
  obtain ⟨P₃,hP₃,hsmall⟩:=small_at_polynomial_radius hk₀ hk hη M hc
  refine ⟨P₁+P₂+P₃,by positivity,?_⟩
  intro p hp A κ ξ ζ e τ he hcent
  let s:=(κ,ξ)
  let t:=(κ,ζ)
  let d:=A.d s
  let z:=pullPair D e he (A.z t)
  have hz:=(hmatch p (by linarith) ρ H Cg m η M Cc χ A κ ξ ζ e τ he hcent)
  have hsol:=transported_correction_solves D hg e he τ hχ.continuous A κ ξ ζ hcent hz
  have Hsmall (y:K):‖A.z (κ,y)‖≤c/d.p^2:=by
    rw [show d.p=p from A.hdp _]
    have h:=(A.small (κ,y))
    simp only [A.hdp,A.hdk] at h
    exact h.trans (hsmall p (by linarith) κ κ.property)
  have hU:=huniq d (by rw [show d.p=p from A.hdp _];linarith) (A.toCorrection hχ.continuous s)
  have hleft:=hU z _ ((pullPair_norm D e he _).trans (Hsmall ζ)) hsol
  have hright:=hU (A.z s) _ (Hsmall ξ) (A.solution s)
  have hpair:z=A.z s:=hleft.1.trans hright.1.symm
  have hback:=background_fields_isometric D hg e he τ A κ ξ ζ hcent hz
  have hfield (x:E) (hx:x∈closure D.region):
      A.correctedU t (e x)=A.correctedU s x ∧ A.correctedV t (e x)=A.correctedV s x:=by
    have h₁:=pullClosed_extension D e he (A.z t).1 hx
    have h₂:=pullClosed_extension D e he (A.z t).2 hx
    change closedDatumExtension (A.z t).1 (e x)=closedDatumExtension z.1 x at h₁
    change closedDatumExtension (A.z t).2 (e x)=closedDatumExtension z.2 x at h₂
    rw [hpair] at h₁ h₂
    exact ⟨congrArg₂ (·+·) (hback x hx).1 h₁,congrArg₂ (·+·) (hback x hx).2.1 h₂⟩
  have hu:EqOn ((A.correctedU t)∘e) (A.correctedU s) (closure D.region):=fun _ hx=>(hfield _ hx).1
  have hv:EqOn ((A.correctedV t)∘e) (A.correctedV s) (closure D.region):=fun _ hx=>(hfield _ hx).2
  refine ⟨hu,hv,?_⟩
  have hsumU:ContDiffOn ℝ 2 (A.d t).sumU (closure D.region):=
    ContDiffOn.sum (fun j _=>((A.d t).hspec j).2.2.1)
  have hsumV:ContDiffOn ℝ 2 (A.d t).sumV (closure D.region):=
    ContDiffOn.sum (fun j _=>((A.d t).hspec j).2.2.2.1)
  intro i
  have hcircle (θ:ℝ):ξ.val (τ i)+(3*ρ) • circleNormal θ∈D.region:=by
    apply hinside ξ.val ξ.property (τ i)
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,circleNormal_norm,Real.norm_eq_abs,abs_of_pos (by positivity),mul_one]
    linarith
  have hF:=nonlinearForce_isometry D e he p ((κ:ℝ)*p) _ _ _ _ _ _ hcircle (hu.mono subset_closure)
    (hv.mono subset_closure) ((((hsumU.of_le (by norm_num)).add (A.zC1 t).1).differentiableOn (by norm_num)).mono subset_closure)
    ((((hsumV.of_le (by norm_num)).add (A.zC1 t).2).differentiableOn (by norm_num)).mono subset_closure)
  unfold ActualReducedFamily.normalizedForce ActualReducedFamily.force
  rw [hcent,hF,map_smul]

end PlanarArxiv.AnnularGreen
