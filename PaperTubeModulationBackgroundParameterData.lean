import TubeModulationGramEquiv
import PaperTubeModulationBackgroundMoment

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell Geometric
  ReducedEquations TransportCorrection Residual.Spatial Matching ConstructedNondegenerate
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
  {K:Set (Fin N→E)}

/-- Only the actual approximate background and its ordinary BCF derivative.
There is no corrected solution, tangent-matrix estimate, or invertibility field. -/
structure BackgroundParameterData
    (d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K) (i:Fin N) (k:Fin 2) where
  Z : (Fin N→E)→Fin N→ℝ×ℝ
  RU : (Fin N→E)→Fin N→E→ℝ
  RV : (Fin N→E)→Fin N→E→ℝ
  BU : ℝ→closure Ω→ᵇℝ
  BV : ℝ→closure Ω→ᵇℝ
  DBU : closure Ω→ᵇℝ
  DBV : closure Ω→ᵇℝ
  hUbase : EqOn (fun x=>∑j,matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq
    d.ξ (Z d.ξ) (RU d.ξ) j x) d.sumU Ω
  hVbase : EqOn (fun x=>∑j,matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq
    d.ξ (Z d.ξ) (RV d.ξ) j x) d.sumV Ω
  hBU : HasDerivAt BU DBU 0
  hBV : HasDerivAt BV DBV 0
  hvalues : ∀ᶠt in 𝓝 (0:ℝ),let ξ:=d.ξ+t • configurationCoordinateDirection i k;
    ∀x:closure Ω,
    BU t x=(∑j,matchedProjectionU hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RU ξ) j x) ∧
    BV t x=(∑j,matchedProjectionV hΩ hb hg d.p d.κ d.hp d.hq ξ (Z ξ) (RV ξ) j x)

theorem BackgroundParameterData.moment_error
    {d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K} {i:Fin N} {k:Fin 2}
    (D:BackgroundParameterData d i k)
    {χ ζ:ℝ→ℝ} (hρ:0<ρ) (hχ:Continuous χ) (hζ:Continuous ζ) (hχb:∀r,|χ r|≤1)
    (hinside:∀j,ball (d.ξ j) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))
    (hχcut:∀r,2*ρ≤r→χ r=0)
    (hone:∀r, 0 ≤ r → r ≤ 13*ρ/4 → ζ r=1) (hcut:∀r,7*ρ/2≤r→ζ r=0)
    {σ η Cd:ℝ} (hCd:0≤Cd)
    (hdata:TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ
      (configurationCoordinateDirection i k) χ m σ η Cd) (j:Fin N) (h:Fin 2) :
    |(d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)))*
      (∫x in Ω,d.testingWeight χ (j,h) x*(closedDatumExtension D.DBU x+closedDatumExtension D.DBV x))+
      (if i=j then backgroundTranslationGram d χ j h k else 0)|≤
      testingMass*Cd*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)) :=
  background_ordinary_moment_error_bound d hρ hχ hζ hχb hinside hsep hχcut hone hcut
    _ _ (closedDatumExtension D.DBU).continuous (closedDatumExtension D.DBV).continuous i j k h hCd
    (background_bcf_transport_bound d D.Z D.RU D.RV D.hUbase D.hVbase ζ χ i k
      D.BU D.BV D.DBU D.DBV D.hBU D.hBV D.hvalues hdata)

/-- Uniform ordinary-parameter moment asymptotics for the approximate
background. The actual transport theorem supplies the error; the leading
matrix is derived from the background's own Gram, not the corrected matrix. -/
theorem background_ordinary_moment_uniform_entries
    (hk₀:0<k₀) (hk:k₀≤k₁) (hH:0≤H) (hρ:0<ρ) (hCg:0≤Cg) (hCr:0≤Cr) (hm : 2 < m)
    {χ ζ:ℝ→ℝ} (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχcut:∀s, 2*ρ ≤ s → χ s=0) (hζ:Continuous ζ)
    (hone:∀r, 0 ≤ r → r ≤ 13*ρ/4 → ζ r=1) (hcut:∀r,7*ρ/2≤r→ζ r=0)
    {Cd ε:ℝ} (hCd:0≤Cd) (hε:0<ε) :
    ∃P:ℝ,0<P ∧ ∀d:ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P≤d.p→
      (∀j,ball (d.ξ j) (4*ρ)⊆Ω)→
      (∀i j,i≠j→Disjoint (ball (d.ξ i) (4*ρ)) (ball (d.ξ j) (4*ρ)))→
      ∀i:Fin N,∀k:Fin 2,∀D:BackgroundParameterData d i k,∀σ η:ℝ,
      TransportData.Estimates hΩ hb hg d.p d.κ d.hp d.hq D.Z D.RU D.RV ζ d.ξ
        (configurationCoordinateDirection i k) χ m σ η Cd→∀j:Fin N,∀h:Fin 2,
      |(d.p*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1)))*
        (∫x in Ω,d.testingWeight χ (j,h) x*(closedDatumExtension D.DBU x+closedDatumExtension D.DBV x))+
        (if i=j ∧ h=k then canonicalTranslationGram d.κ else 0)|≤ε := by
  classical
  obtain ⟨PG,hPG,hgram⟩:=background_translation_gram_uniform_entries
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hg:=hg) (K:=K) hk₀ hk hH hρ hCg hCr hm hχ hnear hχ01 hχcut (half_pos hε)
  let lam0:=k₀/(2*(1+k₁))
  have hlam0:0<lam0:=by dsimp only [lam0]; have : 0<k₁:=hk₀.trans_le hk; positivity
  let A:=testingMass*Cd*(Real.exp H/lam0)
  have hA:0≤A:=by dsimp only [A]; exact mul_nonneg (mul_nonneg testingMass_nonneg hCd) (by positivity)
  refine ⟨max PG (2*A/ε),hPG.trans_le (le_max_left _ _),?_⟩
  intro d hpP hinside hsep i k D σ η hdata j h
  have hp:0<d.p:=zero_lt_one.trans d.hp
  have hB:∀s,|χ s|≤1:=fun s=>by rw [abs_of_nonneg (hχ01 s).1]; exact (hχ01 s).2
  have he:=D.moment_error hρ hχ.continuous hζ hB hinside hsep hχcut hone hcut hCd hdata j h
  have hs:=shifted_concentration_scale_reciprocal hp hlam0
    (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (d.hz j).1
  have heA : testingMass*Cd*Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))≤ε/2 := by
    have h₁:=mul_le_mul_of_nonneg_left hs (mul_nonneg testingMass_nonneg hCd)
    have h₂:(2*A/ε)≤d.p:=(le_max_right _ _).trans hpP
    have h₃:A/d.p≤ε/2:=by
      apply (div_le_iff₀ hp).mpr
      have := (div_le_iff₀ hε).mp h₂
      linarith
    exact h₁.trans (by simpa only [A,mul_div_assoc] using h₃)
  have hg0:=hgram d ((le_max_left _ _).trans hpP) hinside j h k
  have hgb:|(if i=j then backgroundTranslationGram d χ j h k else 0)-
      (if i=j ∧ h=k then canonicalTranslationGram d.κ else 0)|≤ε/2 := by
    by_cases hij:i=j
    · simpa only [hij,if_true,true_and] using hg0
    · simp only [hij,if_false,false_and,sub_self,abs_zero]
      exact (half_pos hε).le
  have htri (a b c:ℝ):|a+c|≤|a+b|+|b-c|:=by
    have heq:a+c=(a+b)-(b-c):=by ring
    rw [heq]
    exact abs_sub _ _
  exact (htri _ _ _).trans (by linarith)

end PlanarArxiv.Construction
