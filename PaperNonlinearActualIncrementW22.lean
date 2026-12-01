import PaperNonlinearActualInnerH2
import NonlinearPhysicalSpatialSobolev
import PaperNonlinearNormalizedBaseJets
import PaperNonlinearNormalizedErrorSmall
import ResidualAmplitudeLower
import NonlinearSpatialW22Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual physical nonlinear source increments of the same correction
have uniformly small genuine W22 size. Base jets, amplitude lower bounds,
the entire perturbation segment and correction H2 are all supplied internally. -/
theorem actual_nonlinear_inner_increment_w22 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 1 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM:0 < M) (hCc:0 ≤ Cc) (hR:0 < R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c:Fin N×Fin 2→ℝ,
      let a:=(Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F:=-d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      ∀i,
      let δ:=Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1))
      let v:=fun y:E=>closedDatumExtension z.1 (d.ξ i+δ•y)
      let w:=fun y:E=>closedDatumExtension z.2 (d.ξ i+δ•y)
      HasActualW22Bound
        (fun y=>δ^2*((max (d.sumV (d.ξ i+δ•y)+w y) 0)^d.p-
          (max (d.sumV (d.ξ i+δ•y)) 0)^d.p)) (ball 0 R) (C*a) ∧
      HasActualW22Bound
        (fun y=>δ^2*((max (d.sumU (d.ξ i+δ•y)+v y) 0)^(d.κ*d.p)-
          (max (d.sumU (d.ξ i+δ•y)) 0)^(d.κ*d.p))) (ball 0 R) (C*a) := by
  have hm2 : 2 < m := by linarith
  obtain ⟨P₁,C₁,hP₁,hC₁,hOne⟩ := actual_nonlinear_inner_C1_holder
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hR
    (α:=1/2) (by norm_num) (by norm_num)
  obtain ⟨P₂,C₂,hP₂,hC₂,hTwo⟩ := actual_nonlinear_inner_w22
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hR
  obtain ⟨PB,MB,hPB,hMB,hBase⟩ := uniform_normalized_base_jets
    hΩ hb hgraph hJ hk₀ hk hm2 hρ hH hCg hCr hinside hsep hR
  obtain ⟨PE,CE,hPE,hCE,hError⟩ := uniform_normalized_background_error_C2_small
    hΩ hb hgraph hJ hk₀ hk hm2 hρ hH hCg hCr hinside hsep hR
  let HE := CE*(Real.exp H+1)
  have hHE : 0≤HE := by dsimp [HE]; positivity
  obtain ⟨PP,CP,hPP,hCP,hPower⟩ := uniform_actual_physical_spatial_w22 hJ hk₀ hk hm2 hHE hH
  obtain ⟨PS,hPS,hShift⟩ := hJ.uniform_shift hk₀ hk hH
  let b0 := Real.exp (-(2*H+2/k₀+2*k₁+1))
  have hb0 : 0<b0 := Real.exp_pos _
  have hk1 : 0<k₁ := hk₀.trans_le hk
  obtain ⟨PT,hPT,hThreshold⟩ := actual_concentration_contraction_threshold
    (M:=C₁*(1+k₁)/b0) (D:=0) (C₀:=1) hk₀ hk hη (by positivity) (by norm_num) (by norm_num)
  let V := (volume (ball (0:E) R)).toReal^(1/2 : ℝ)
  refine ⟨P₁+P₂+PB+PE+PP+PS+PT,CP*(16*C₂+C₁*(4*MB^2+16*MB+9)*V),
    by positivity,by dsimp [V]; positivity,?_⟩
  intro d hd z c a F hs hz hc i δ v w
  have hp : 0<d.p := by linarith [d.hp]
  have hkappa : 0<d.κ := hk₀.trans_le d.hκ.1
  have ha : 0<a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hδ : 0<δ := Real.exp_pos _
  obtain ⟨_hmap,hC1,_⟩ := hOne d (by linarith) z c hs hz hc i
  obtain ⟨hvC,hwC,hvW,hwW⟩ := hTwo d (by linarith) z c hs hz hc i
  obtain ⟨_hmapB,hbUC,hbVC,hbj⟩ := hBase d (by linarith) i
  obtain ⟨_heUC,_heVC,hej⟩ := hError d (by linarith) i
  let L := d.p*concentrationRate d.κ+(d.z i).1
  let A := amplitudeU d.p (d.κ*d.p) L
  let B := amplitudeV d.p (d.κ*d.p) L
  let bU := fun y:E=>(d.κ*d.p/A)*d.sumU (d.ξ i+δ•y)-d.κ*d.p
  let bV := fun y:E=>(d.p/B)*d.sumV (d.ξ i+δ•y)-d.p
  let eU := fun y:E=>(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)
  let eV := fun y:E=>(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)
  let sol := matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
  have hshift := hShift d.p d.κ (d.z i).2 (by linarith) d.hκ (d.hz i).2
  obtain ⟨hp3,hq3,hPow⟩ := hPower d.p d.κ _ (d.z i).1 (by linarith) d.hκ hshift (d.hz i).1
  have hrate : 0≤concentrationRate d.κ :=
    (concentrationRate_compact_bounds hk₀ d.hκ).1.le.trans (concentrationRate_compact_bounds hk₀ d.hκ).2.1
  have hAB := (uniform_compact_amplitude_lower k₀ k₁ H hk₀ hk hH).2
    d.p d.κ (concentrationRate d.κ) (d.z i).1 (by linarith) (by linarith)
    d.hκ hrate (d.hz i).1
  have hA : 0<A := hb0.trans_le hAB.1
  have hB : 0<B := hb0.trans_le hAB.2
  have heps : Real.exp (-(d.p*concentrationRate d.κ))≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hepspow : Real.exp (-(d.p*concentrationRate d.κ))^(m-2)≤1 :=
    Real.rpow_le_one (Real.exp_pos _).le heps (by linarith)
  have hdelta : δ≤Real.exp H := Real.exp_le_exp.mpr (by
    have hell := (abs_le.mp (d.hz i).1).1
    nlinarith)
  have herrors (y:E) (hy:y∈ball (0:E) R) : |eU y|≤HE ∧ |eV y|≤HE := by
    have hy' : y∈closedBall (0:E) (2*R) := ball_subset_closedBall (ball_subset_ball (by linarith) hy)
    have hh := hej y hy'
    have hCe : CE*(δ+Real.exp (-(d.p*concentrationRate d.κ))^(m-2))≤HE :=
      mul_le_mul_of_nonneg_left (add_le_add hdelta hepspow) hCE.le
    change |eU y|+|eV y|+_+_+_+_≤_ at hh
    constructor <;> nlinarith only [hh,hCe,norm_nonneg (fderiv ℝ eU y),norm_nonneg (fderiv ℝ eV y),
      norm_nonneg (iteratedFDeriv ℝ 2 eU y),norm_nonneg (iteratedFDeriv ℝ 2 eV y),abs_nonneg (eU y),abs_nonneg (eV y)]
  have hform := actual_normalized_background_formulas d i
  have hbase (y:E) (hy:y∈ball (0:E) R) :
      (‖fderiv ℝ bV y‖≤MB ∧ ‖iteratedFDeriv ℝ 2 bV y‖≤MB) ∧
      (‖fderiv ℝ bU y‖≤MB ∧ ‖iteratedFDeriv ℝ 2 bU y‖≤MB) := by
    have hy' : y∈ball (0:E) (2*R) := ball_subset_ball (by linarith) hy
    have h1 := hbj y hy' 1 (by omega) (by omega)
    have h2 := hbj y hy' 2 (by omega) (by omega)
    simp only [norm_iteratedFDeriv_one] at h1
    change ‖fderiv ℝ bU y‖+‖fderiv ℝ bV y‖≤MB at h1
    change ‖iteratedFDeriv ℝ 2 bU y‖+‖iteratedFDeriv ℝ 2 bV y‖≤MB at h2
    constructor <;> constructor <;> linarith [norm_nonneg (fderiv ℝ bU y),norm_nonneg (fderiv ℝ bV y),
      norm_nonneg (iteratedFDeriv ℝ 2 bU y),norm_nonneg (iteratedFDeriv ℝ 2 bV y)]
  have hcor (y:E) (hy:y∈ball (0:E) R) :
      (|w y|≤C₁*a ∧ ‖fderiv ℝ w y‖≤C₁*a) ∧ (|v y|≤C₁*a ∧ ‖fderiv ℝ v y‖≤C₁*a) := by
    have hh := hC1 y (ball_subset_closedBall hy)
    change |v y|+‖fderiv ℝ v y‖+(|w y|+‖fderiv ℝ w y‖)≤C₁*a at hh
    constructor <;> constructor <;> linarith [abs_nonneg (v y),abs_nonneg (w y),
      norm_nonneg (fderiv ℝ v y),norm_nonneg (fderiv ℝ w y)]
  have ht := (hThreshold d.p d.κ (by linarith) d.hκ).2.1
  have hsmall : d.p*(C₁*a)*(1+k₁)≤b0 := by
    have hh := (le_div_iff₀ hp).mp ht
    have hhh := mul_le_mul_of_nonneg_right hh hb0.le
    field_simp at hhh
    nlinarith only [hhh]
  have hsmallV : (d.p/B)*(C₁*a)≤1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_one hB).mpr
    have hx : 0≤d.p*(C₁*a)*k₁ := by positivity
    nlinarith [hAB.2]
  obtain ⟨ww,wwd,hww⟩ := hwW
  obtain ⟨wv,wvd,hwv⟩ := hvW
  have hsmallU : ((d.κ*d.p)/A)*(C₁*a)≤1 := by
    rw [div_mul_eq_mul_div]
    apply (div_le_one hA).mpr
    have hkp := mul_le_mul_of_nonneg_right d.hκ.2 (by positivity : 0≤d.p*(C₁*a))
    nlinarith [hAB.1]
  obtain ⟨hV,hU⟩ := hPow sol (ball 0 R) isOpen_ball isBounded_ball bV w eV bU v eU MB (C₁*a)
    hMB.le (by positivity) hsmallV hsmallU
    (hbVC.mono (ball_subset_ball (by linarith))) (hwC.mono (ball_subset_ball (by linarith)))
    (hbUC.mono (ball_subset_ball (by linarith))) (hvC.mono (ball_subset_ball (by linarith)))
    (fun y hy=>⟨congrFun hform.2 y,(herrors y hy).2⟩)
    (fun y hy=>⟨congrFun hform.1 y,(herrors y hy).1⟩)
    (fun y hy=>(hbase y hy).1) (fun y hy=>(hbase y hy).2)
    (fun y hy=>(hcor y hy).1) (fun y hy=>(hcor y hy).2) ww wwd wv wvd
  have heV (y:E) : (B/d.p)*(d.p+bV y)=d.sumV (d.ξ i+δ•y) := by dsimp [bV]; field_simp; ring
  have heU (y:E) : (A/(d.κ*d.p))*(d.κ*d.p+bU y)=d.sumU (d.ξ i+δ•y) := by dsimp [bU]; field_simp; ring
  have hV' := hV.mono (show CP*(16*w22Size ww wwd+C₁*a*(4*MB^2+16*MB+9)*V)≤
      (CP*(16*C₂+C₁*(4*MB^2+16*MB+9)*V))*a by nlinarith [mul_le_mul_of_nonneg_left hww hCP.le])
  have hU' := hU.mono (show CP*(16*w22Size wv wvd+C₁*a*(4*MB^2+16*MB+9)*V)≤
      (CP*(16*C₂+C₁*(4*MB^2+16*MB+9)*V))*a by nlinarith [mul_le_mul_of_nonneg_left hwv hCP.le])
  constructor
  · apply hV'.congr isOpen_ball
    intro y _
    change δ^2*((max ((B/d.p)*(d.p+bV y)+w y) 0)^d.p-
      (max ((B/d.p)*(d.p+bV y)) 0)^d.p)=_
    rw [heV]
  · apply hU'.congr isOpen_ball
    intro y _
    change δ^2*((max ((A/(d.κ*d.p))*(d.κ*d.p+bU y)+v y) 0)^(d.κ*d.p)-
      (max ((A/(d.κ*d.p))*(d.κ*d.p+bU y)) 0)^(d.κ*d.p))=_
    rw [heU]

end PlanarArxiv.Construction

