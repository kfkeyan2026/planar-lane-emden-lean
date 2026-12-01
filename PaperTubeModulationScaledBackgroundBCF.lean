import TubeModulationGramEquiv
import PaperTubeModulationBackgroundBCF
import PaperTubeModulationGlobalGradient
import ReducedCoordinateOperatorBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open ProjectedLinear NonlinearFixedPoint LinearInverse ProjectionCell Geometric Matching ReducedEquations TransportCorrection
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
  {K:Set (Fin N→E)}

/-- A bound on the original open domain controls the native pair BCF norm.
Only continuity and density of the domain in its closure are used. -/
theorem bcf_pair_norm_bound_on_domain
    (f g:closure Ω→ᵇℝ) {s C:ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C)
    (h:∀x∈Ω,s*(|closedDatumExtension f x|+|closedDatumExtension g x|)≤C) :
    ‖s • (f,g)‖≤C := by
  have hclosure:∀x∈closure Ω,s*(|closedDatumExtension f x|+|closedDatumExtension g x|)≤C:=by
    apply le_on_closure h
    · exact (continuous_const.mul ((closedDatumExtension f).continuous.abs.add
        (closedDatumExtension g).continuous.abs)).continuousOn
    · exact continuous_const.continuousOn
  change max ‖s • f‖ ‖s • g‖≤C
  apply max_le
  · apply (BoundedContinuousFunction.norm_le hC).mpr
    intro x
    have hh:=hclosure x x.property
    rw [closedDatumExtension_apply _ x x.property,closedDatumExtension_apply _ x x.property] at hh
    simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg hs]
    nlinarith [abs_nonneg (g x)]
  · apply (BoundedContinuousFunction.norm_le hC).mpr
    intro x
    have hh:=hclosure x x.property
    rw [closedDatumExtension_apply _ x x.property,closedDatumExtension_apply _ x x.property] at hh
    simp only [BoundedContinuousFunction.smul_apply,smul_eq_mul,Real.norm_eq_abs,
      abs_mul,abs_of_nonneg hs]
    nlinarith [abs_nonneg (f x)]

/-- True ordinary background derivatives in the BCF norm, after the
manuscript's fixed reference-scale rescaling. The transported derivative
comes from Lemma 4.2 and the spatial gradient from the actual background. -/
theorem BackgroundParameterData.scaled_norm_bound
    {d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    {i:Fin N} {k:Fin 2} (D:BackgroundParameterData d i k)
    (hk₀:0<k₀) {ζ χ:ℝ→ℝ} (hζ:∀r≥0,|ζ r|≤1)
    {σ η Cd Cgrad δref R:ℝ} (hCd:0≤Cd) (hCg:0≤Cgrad) (hδref:0≤δref) (hR:0≤R)
    (hdata:TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ
      (configurationCoordinateDirection i k) χ m σ η Cd)
    (hgrad:∀x∈Ω,d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))*
      (‖fderiv ℝ d.sumU x‖+‖fderiv ℝ d.sumV x‖)≤Cgrad)
    (hratio:δref/Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))≤R) :
    ‖(d.p*δref) • (D.DBU,D.DBV)‖≤R*(Cd*Real.exp H+Cgrad) := by
  have hp:0<d.p:=zero_lt_one.trans d.hp
  let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
  have hδ:0<δ:=Real.exp_pos _
  have ht:=background_bcf_transport_pair_bound d D.Z D.RU D.RV D.hUbase D.hVbase
    ζ χ i k D.BU D.BV D.DBU D.DBV D.hBU D.hBV D.hvalues hdata
  apply bcf_pair_norm_bound_on_domain D.DBU D.DBV (mul_nonneg hp.le hδref) (by positivity)
  intro x hx
  have htu:=ht x hx
  have haU:|ζ ‖x-d.ξ i‖*coordinatePartial d.sumU k x|≤‖fderiv ℝ d.sumU x‖:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hζ _ (norm_nonneg _)) (abs_nonneg _)).trans
      (by simpa only [one_mul] using coordinatePartial_le_fderiv_norm d.sumU x k)
  have haV:|ζ ‖x-d.ξ i‖*coordinatePartial d.sumV k x|≤‖fderiv ℝ d.sumV x‖:=by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hζ _ (norm_nonneg _)) (abs_nonneg _)).trans
      (by simpa only [one_mul] using coordinatePartial_le_fderiv_norm d.sumV x k)
  have habs (a b:ℝ):|a|≤|a+b|+|b|:=by
    simpa only [add_sub_cancel_right] using abs_sub (a+b) b
  have hpoint:|closedDatumExtension D.DBU x|+|closedDatumExtension D.DBV x|≤
      Cd/d.p+(‖fderiv ℝ d.sumU x‖+‖fderiv ℝ d.sumV x‖):=by
    linarith [habs (closedDatumExtension D.DBU x) (ζ ‖x-d.ξ i‖*coordinatePartial d.sumU k x),
      habs (closedDatumExtension D.DBV x) (ζ ‖x-d.ξ i‖*coordinatePartial d.sumV k x)]
  have hs:d.p*δ*(|closedDatumExtension D.DBU x|+|closedDatumExtension D.DBV x|)≤Cd*Real.exp H+Cgrad:=by
    calc
      _ ≤ d.p*δ*(Cd/d.p+(‖fderiv ℝ d.sumU x‖+‖fderiv ℝ d.sumV x‖)):=
        mul_le_mul_of_nonneg_left hpoint (by positivity)
      _ = Cd*δ+d.p*δ*(‖fderiv ℝ d.sumU x‖+‖fderiv ℝ d.sumV x‖):=by field_simp [hp.ne']
      _ ≤ Cd*Real.exp H+Cgrad:=add_le_add
        (mul_le_mul_of_nonneg_left (actual_scale_le_exp_bound hk₀ d i) hCd) (hgrad x hx)
  calc
    _ = (δref/δ)*(d.p*δ*(|closedDatumExtension D.DBU x|+|closedDatumExtension D.DBV x|)):=by
      field_simp [hδ.ne']
    _ ≤ (δref/δ)*(Cd*Real.exp H+Cgrad):=mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ R*(Cd*Real.exp H+Cgrad):=mul_le_mul_of_nonneg_right hratio (by positivity)

/-- All constants are selected before the actual background and its true
ordinary derivatives. No spatial-gradient bound is a terminal premise. -/
theorem actual_background_scaled_coordinate_BCF {l u:ℝ}
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {ζ χ:ℝ→ℝ} (hζ:∀r≥0,|ζ r|≤1) {Cd R:ℝ} (hCd:0≤Cd) (hR:0≤R) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      ∀i:Fin N,∀k:Fin 2,∀D:BackgroundParameterData d i k,∀σ η δref:ℝ,0≤δref→
      δref/Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))≤R→
      TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ
        (configurationCoordinateDirection i k) χ m σ η Cd→
      ‖(d.p*δref) • (D.DBU,D.DBV)‖≤C := by
  obtain ⟨P,Cg0,hP,hCg0,hgrad⟩:=actual_background_global_scaled_gradient
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
  refine ⟨P,R*(Cd*Real.exp H+Cg0)+1,hP,by positivity,?_⟩
  intro d hp i k D σ η δref hδref hratio hdata
  exact (D.scaled_norm_bound hk₀ hζ hCd hCg0.le hδref hR hdata (hgrad d hp i) hratio).trans
    (by linarith)

end PlanarArxiv.Construction

