import IndividualPeaksOuterAnnulus
import PaperIndividualPeaksPhysicalFlux
import PaperNonlinearActualAnnularGradient
import PaperCorrectionClosedPair
import NonlinearExponentialSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open RadialPower.IndividualPeaks
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology
namespace PlanarArxiv.Construction
open LinearInverse NonlinearFixedPoint ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Strict outward radial decrease of the same actual corrected components
through the whole expanding rescaled annulus. All gradient estimates are
derived from the actual projected PDE and the actual matching data. -/
theorem actual_corrected_outer_annulus {N : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀:0 < α₀) (hα₀1:α₀ < 1)
    {k₀ k₁ m l u ρ H Cg Cr σ η Ccorr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K : Set (Fin N→Plane)} (hK : IsCompact K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ→ℝ} (hχb : ∀s,|χ s|≤1) (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hCcorr : 0 < Ccorr) :
    ∃R ρs P : ℝ,1 ≤ R ∧ 0 < ρs ∧ ρs ≤ ρ/2 ∧ 0 < P ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P ≤ d.p → ∀a : ActualNonlinearCorrection d χ η Ccorr,∀i x,
      R*Real.exp (-(d.p*concentrationRate d.κ+(d.z i).1)) ≤ ‖x-d.ξ i‖ →
      ‖x-d.ξ i‖ ≤ ρs →
      fderiv ℝ (fun y=>d.sumU y+a.φ y) x (x-d.ξ i) < 0 ∧
      fderiv ℝ (fun y=>d.sumV y+a.ψ y) x (x-d.ξ i) < 0 := by
  have hm2 : 2 < m := by linarith
  obtain ⟨R,c,Pf,hR,hc,hPf,hflux⟩ := uniform_actual_cell_radial_flux
    (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) (ρ:=ρ) (Cg:=Cg) (Cr:=Cr) (K:=K)
    hJ hk₀ hk (by linarith) hH
  obtain ⟨Pb,B,hPb,hB,hbackground⟩ :=
    ActualLinearBackground.uniform_localBackgroundRemainders_jets
      hJ hk₀ hk hm2 hρ hH hCg hCr hinside hsep
  obtain ⟨Pa,G,hPa,hG,hann⟩ := actual_nonlinear_annular_gradient
    (M:=Ccorr) (Cc:=Ccorr) hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr
    hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hCcorr hCcorr.le
  obtain ⟨Pe,hPe,hsmall⟩ := actual_concentration_contraction_threshold
    (M:=G) (D:=0) (C₀:=c/4) hk₀ hk hη hG (by norm_num) (by positivity)
  let ρs := min (ρ/2) (c/(4*B))
  have hρs : 0 < ρs := lt_min (by positivity) (by positivity)
  refine ⟨R,ρs,Pf+Pb+Pa+Pe,hR,hρs,min_le_left _ _,by positivity,?_⟩
  intro d hp a i x hxR hxρs
  have hpF : Pf ≤ d.p := by linarith
  have hpB : Pb ≤ d.p := by linarith
  have hpA : Pa ≤ d.p := by linarith
  have hpE : Pe ≤ d.p := by linarith
  have hp0 : 0 < d.p := zero_lt_one.trans d.hp
  let r := ‖x-d.ξ i‖
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hR) (Real.exp_pos _)) hxR
  have hrρ : r ≤ ρ/2 := hxρs.trans (min_le_left _ _)
  have hxΩ : x∈Ω := hinside d.ξ d.hξ i (mem_ball.mpr (by
    rw [dist_eq_norm]; change r < 4*ρ; linarith))
  have hcell := hflux d hpF i x hxR
  have hbgrad := hbackground d hpB i x (mem_closedBall.mpr (by
    simpa only [dist_eq_norm] using hrρ)) 1 (by norm_num) (by norm_num)
  simp only [norm_iteratedFDeriv_one] at hbgrad
  have hcorr := hann d hpA a.closedPair a.c a.closedPair_solution
    a.closedPair_norm a.multiplierSmall i x hr0 (by linarith)
  have heU : closedDatumExtension a.closedPair.1 =ᶠ[𝓝 x] a.φ := by
    filter_upwards [hΩ.mem_nhds hxΩ] with y hy
    exact a.closedPair_eq.1 (subset_closure hy)
  have heV : closedDatumExtension a.closedPair.2 =ᶠ[𝓝 x] a.ψ := by
    filter_upwards [hΩ.mem_nhds hxΩ] with y hy
    exact a.closedPair_eq.2 (subset_closure hy)
  rw [heU.fderiv_eq,heV.fderiv_eq] at hcorr
  have hsmall' := (hsmall d.p d.κ hpE d.hκ).2.1
  have hBr : B*r ≤ c/4 := by
    have hr := hxρs.trans (min_le_right (ρ/2) (c/(4*B)))
    have hh := (le_div_iff₀ (show 0 < 4*B by positivity)).mp hr
    nlinarith only [hh]
  have hbacksmall : (B/d.p)*r ≤ (c/4)/d.p := by
    calc
      _ = (B*r)/d.p := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hBr hp0.le
  have hderiv (v : Plane→ℝ) : fderiv ℝ v x (x-d.ξ i) ≤ ‖fderiv ℝ v x‖*r := by
    exact (le_abs_self _).trans ((fderiv ℝ v x).le_opNorm _)
  have hbU : fderiv ℝ (d.localBackgroundRemainderU i) x (x-d.ξ i) ≤ (c/4)/d.p := by
    exact (hderiv _).trans ((mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hbgrad) hr0.le).trans hbacksmall)
  have hbV : fderiv ℝ (d.localBackgroundRemainderV i) x (x-d.ξ i) ≤ (c/4)/d.p := by
    exact (hderiv _).trans ((mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_left (norm_nonneg _)).trans hbgrad) hr0.le).trans hbacksmall)
  have hcorr' : r*(‖fderiv ℝ a.φ x‖+‖fderiv ℝ a.ψ x‖) ≤ (c/4)/d.p :=
    hcorr.trans hsmall'
  have haU : fderiv ℝ a.φ x (x-d.ξ i) ≤ (c/4)/d.p := by
    have hh : r*‖fderiv ℝ a.φ x‖ ≤ r*(‖fderiv ℝ a.φ x‖+‖fderiv ℝ a.ψ x‖) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ a.ψ x))) hr0.le
    exact (hderiv _).trans (by nlinarith only [hh,hcorr'])
  have haV : fderiv ℝ a.ψ x (x-d.ξ i) ≤ (c/4)/d.p := by
    have hh : r*‖fderiv ℝ a.ψ x‖ ≤ r*(‖fderiv ℝ a.φ x‖+‖fderiv ℝ a.ψ x‖) := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (norm_nonneg (fderiv ℝ a.φ x))) hr0.le
    exact (hderiv _).trans (by nlinarith only [hh,hcorr'])
  have hbC := d.localBackgroundRemainders_contDiffOn i
  have hcC := matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z i
  have haC := actual_nonlinear_correction_interior_C2 hχ hnear a
  have hUdiff := hcC.1.differentiable (by norm_num) x
  have hVdiff := hcC.2.differentiable (by norm_num) x
  have hBUdiff := (hbC.1.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by norm_num)
  have hBVdiff := (hbC.2.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by norm_num)
  have hAUdiff := (haC.1.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by norm_num)
  have hAVdiff := (haC.2.contDiffAt (hΩ.mem_nhds hxΩ)).differentiableAt (by norm_num)
  have he := d.sum_eq_cell_add_localBackgroundRemainder i
  rw [he.1,he.2]
  dsimp only
  have hdU := ((hUdiff.hasFDerivAt.add hBUdiff.hasFDerivAt).add hAUdiff.hasFDerivAt).fderiv
  have hdV := ((hVdiff.hasFDerivAt.add hBVdiff.hasFDerivAt).add hAVdiff.hasFDerivAt).fderiv
  simp only [Pi.add_def] at hdU hdV
  rw [hdU,hdV]
  simp only [add_apply]
  have hneg : -c/d.p+(c/4)/d.p+(c/4)/d.p < 0 := by
    calc
      _ = -(c/(2*d.p)) := by ring
      _ < 0 := neg_lt_zero.mpr (div_pos hc (by positivity))
  exact ⟨lt_of_le_of_lt (add_le_add (add_le_add hcell.1 hbU) haU) hneg,
    lt_of_le_of_lt (add_le_add (add_le_add hcell.2 hbV) haV) hneg⟩

end PlanarArxiv.Construction
