import PaperNonlinearExteriorPoweredFields
import PaperNonlinearExteriorLiftedSourceHolder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff NNReal ENNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary RadialPower RadialPower.NonlinearFixedPoint
open Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen ProjectionWeak
open BoundaryGeometry.HolderGeometry DifferentialGeometry.Analysis.Schauder
local notation "E" => PlanarPDE.Plane

section Sources
variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m : ℝ}
  {K : Set (Fin N→E)}

def actualCorrectionSourceU
    (d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ→ℝ) (z : (closure Ω→ᵇℝ)×(closure Ω→ᵇℝ)) (c : Fin N×Fin 2→ℝ) (x : E) : ℝ :=
  (max (d.sumV x+closedDatumExtension z.2 x) 0)^d.p-
    (∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)+∑j,c j*d.testingWeight χ j x

def actualCorrectionSourceV
    (d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ→ℝ) (z : (closure Ω→ᵇℝ)×(closure Ω→ᵇℝ)) (c : Fin N×Fin 2→ℝ) (x : E) : ℝ :=
  (max (d.sumU x+closedDatumExtension z.1 x) 0)^(d.κ*d.p)-
    (∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))+∑j,c j*d.testingWeight χ j x
end Sources

/-- The actual localized nonlinear sources, with the SAME shared multiplier,
have a uniform small Holder modulus. All extensions used below are proved
from the original background and correction. -/
theorem actual_localized_correction_source_holder {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1) (hα : 0 < α) (hα1 : α < 1) (hle : α ≤ α₀)
    {k₀ k₁ m l u ρ H Cg Cr σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ξ∈K,∀i j,i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀s,|χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hM : 0 < M) (hCc : 0 ≤ Cc)
    (hr : 0 < r) (hrρ : r ≤ ρ) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,P ≤ d.p →
      ∀z : (closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ),∀c : Fin N × Fin 2 → ℝ,
      let a := (Real.exp (-(d.p*concentrationRate d.κ)))^η
      let F := -d.closedResidual+closedNonlinearPair hb d.p (d.κ*d.p) d.hp d.hq d.closedV d.closedU z
      d.Solution χ (closedDatumExtension F.1) (closedDatumExtension F.2)
        (closedDatumExtension z.1) (closedDatumExtension z.2) c →
      ‖z‖ ≤ M*a → (∑j,|c j|) ≤ Cc*a/d.p →
      let ζ := finiteExteriorCutoff d.ξ r hr
      ∀x∈closure Ω,∀y∈closure Ω,
        |ζ x*actualCorrectionSourceU d χ z c x-ζ y*actualCorrectionSourceU d χ z c y|+
        |ζ x*actualCorrectionSourceV d χ z c x-ζ y*actualCorrectionSourceV d χ z c y| ≤
          C*a*dist x y^(α:ℝ) := by
  obtain ⟨PP,A,hPP,hA,hpow⟩ := actual_truncated_powered_fields_holder hΩ hb hne hg
    hholder hα₀ hα₀1 hα hα1 hle hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb (hχ.of_le (by norm_num)) hnear hM hCc
    (show 0 < r/4 by positivity) (by linarith)
  obtain ⟨PF,B,hPF,hB,hcell⟩ := actual_exterior_cell_source_holder hΩ hb hg hα1.le
    hJ hk₀ hk (by linarith) hρ hH (show 0 < r/8 by positivity) hinside
  obtain ⟨PQ,D,hPQ,hD,hq⟩ := actual_exterior_multiplier_holder hΩ hb hg hα1.le
    hk₀ hk hρ hH hinside hχ hnear (show 0 < r/8 by positivity)
  obtain ⟨L,hL,hprod⟩ := finite_cutoff_holder_product (N:=N) hr hα1.le
  refine ⟨PP+PF+PQ,L*(A+B+2*D*Cc),by positivity,by positivity,?_⟩
  intro d hp z c a F hs hz hc ζ
  obtain ⟨Up,Vp,hUp,hVp,hnp⟩ := hpow d (by linarith) z c hs hz hc
  obtain ⟨Fs,Gs,hnf,hfg⟩ := hcell d (by linarith)
  obtain ⟨W,hnw,hw⟩ := hq d (by linarith) c
  have hp0 : 0 < d.p := by linarith [d.hp]
  have ha : 0 < a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have heps : 0 < Real.exp (-(d.p*concentrationRate d.κ)) := Real.exp_pos _
  have hr0 : 0 < concentrationRate d.κ := by
    have hh := concentrationRate_compact_bounds hk₀ d.hκ
    exact hh.1.trans_le hh.2.1
  have heps1 : Real.exp (-(d.p*concentrationRate d.κ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp0.le hr0.le))
  have hpowle : (Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) ≤ a :=
    Real.rpow_le_rpow_of_exponent_ge heps heps1 (by linarith)
  have hdiv : a/d.p ≤ a := (div_le_iff₀ hp0).mpr (by
    have hh := mul_le_mul_of_nonneg_left d.hp.le ha.le
    simpa only [mul_one] using hh)
  have hnf' : ‖Fs‖+‖Gs‖ ≤ B*a := by
      calc
        _ ≤ B*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p := hnf
        _ ≤ B*a/d.p := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpowle hB.le) hp0.le
        _ = B*(a/d.p) := by ring
        _ ≤ B*a := mul_le_mul_of_nonneg_left hdiv hB.le
  have hcw : ‖W‖ ≤ D*Cc*a := by
    have hc' : (∑j,|c j|) ≤ Cc*a := hc.trans (by
      calc
        _ = Cc*(a/d.p) := by ring
        _ ≤ Cc*a := mul_le_mul_of_nonneg_left hdiv hCc)
    exact hnw.trans ((mul_le_mul_of_nonneg_left hc' hD.le).trans_eq (by ring))
  let SU := Vp-Fs+W
  let SV := Up-Gs+W
  have hsum : ‖SU‖+‖SV‖ ≤ (A+B+2*D*Cc)*a := by
    have h1 := (norm_add_le (Vp-Fs) W).trans (add_le_add (norm_sub_le Vp Fs) le_rfl)
    have h2 := (norm_add_le (Up-Gs) W).trans (add_le_add (norm_sub_le Up Gs) le_rfl)
    dsimp only [SU,SV]
    nlinarith only [h1,h2,hnp,hnf',hcw]
  have hsep' := (original_configuration_cutoff_geometry hρ hr hrρ
    (hinside d.ξ d.hξ) (hsep d.ξ d.hξ)).2
  have heU (x : closure Ω) : ζ x*actualCorrectionSourceU d χ z c x=ζ x*SU x := by
    by_cases hx : ζ x=0
    · rw [hx,zero_mul,zero_mul]
    · have hfar : ∀i,r/8 ≤ ‖(x:E)-d.ξ i‖ := by
        intro i
        have hi := finiteExteriorCutoff_active_far hr hsep' hx i
        rw [dist_eq_norm] at hi
        linarith
      have hn := finiteExteriorCutoff_nested hr hsep' hx
      have hpv := hVp x
      rw [hn,one_mul] at hpv
      dsimp only [SU,actualCorrectionSourceU]
      rw [boundedHolderSpace_add_apply,boundedHolderSpace_sub_apply,hpv,(hfg x hfar).1,hw x hfar]
  have heV (x : closure Ω) : ζ x*actualCorrectionSourceV d χ z c x=ζ x*SV x := by
    by_cases hx : ζ x=0
    · rw [hx,zero_mul,zero_mul]
    · have hfar : ∀i,r/8 ≤ ‖(x:E)-d.ξ i‖ := by
        intro i
        have hi := finiteExteriorCutoff_active_far hr hsep' hx i
        rw [dist_eq_norm] at hi
        linarith
      have hn := finiteExteriorCutoff_nested hr hsep' hx
      have hpu := hUp x
      rw [hn,one_mul] at hpu
      dsimp only [SV,actualCorrectionSourceV]
      rw [boundedHolderSpace_add_apply,boundedHolderSpace_sub_apply,hpu,(hfg x hfar).2,hw x hfar]
  intro x hx y hy
  rw [heU ⟨x,hx⟩,heU ⟨y,hy⟩,heV ⟨x,hx⟩,heV ⟨y,hy⟩]
  have hu := (hprod d.ξ (closure Ω) SU).2 ⟨x,hx⟩ ⟨y,hy⟩
  have hv := (hprod d.ξ (closure Ω) SV).2 ⟨x,hx⟩ ⟨y,hy⟩
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hL.le)
    (Real.rpow_nonneg (dist_nonneg (x:=x) (y:=y)) (α:ℝ))
  simp only [Subtype.dist_eq] at hu hv
  dsimp only [ζ]
  nlinarith only [hu,hv,hh]

end PlanarArxiv.Construction
