import ProjectionBoundedC1SobolevMultiplier
import ProjectionGraphH2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
open RadialPower.ProjectionBoundaryGeometry
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem memW12_congr_ae {Ω : Set E} {f g : E → ℝ}
    (hf : DeGiorgi.MemW1p 2 f Ω) (hfg : f =ᵐ[volume.restrict Ω] g) :
    DeGiorgi.MemW1p 2 g Ω := by
  refine ⟨hf.1.ae_eq hfg,?_⟩
  intro i
  obtain ⟨df,hdf,hd⟩ := hf.2 i
  refine ⟨df,hdf,?_⟩
  intro φ hφ hc hs
  refine (integral_congr_ae ?_).trans (hd φ hφ hc hs)
  filter_upwards [hfg] with x hx
  rw [hx]

/-- The actual normal-recovery formula gains one genuine Sobolev order from
its actual numerator fields. The inverse coefficient is written as one plus
a compact scalar coefficient; no bounded inverse-derivative hypothesis is used. -/
theorem graph_normal_formula_memW12 {Ω : Set E} (hΩ : IsOpen Ω)
    {a : ℝ → ℝ} (ha : ContDiff ℝ 2 a) (hc : HasCompactSupport a)
    {g XX V XY : E → ℝ}
    (hg : DeGiorgi.MemW1p 2 g Ω) (hXX : DeGiorgi.MemW1p 2 XX Ω)
    (hV : DeGiorgi.MemW1p 2 V Ω) (hXY : DeGiorgi.MemW1p 2 XY Ω) :
    DeGiorgi.MemW1p 2
      (fun x => (-g x-XX x+deriv a (x 0)*V x+2*a (x 0)*XY x)/(1+a (x 0)^2)) Ω := by
  have hd : ContDiff ℝ 1 (deriv a) := ha.deriv'
  let wdV := coordinateCompactC1MultiplyWitness hΩ hV.someWitness hd hc.deriv 0
  let waXY := coordinateCompactC1MultiplyWitness hΩ hXY.someWitness (ha.of_le (by norm_num)) hc 0
  let wN := (((hg.someWitness.smul (-1)).add (hXX.someWitness.smul (-1))).add wdV).add
    (waXY.smul 2)
  let b : ℝ → ℝ := fun t => (1+a t^2)⁻¹-1
  have hb : ContDiff ℝ 1 b :=
    ((contDiff_const.add ((ha.of_le (by norm_num)).pow 2)).inv
      (fun _ => by positivity)).sub contDiff_const
  have hbC : HasCompactSupport b := by
    exact hc.comp_left (g := fun t : ℝ => (1+t^2)⁻¹-1) (by norm_num)
  let wbN := coordinateCompactC1MultiplyWitness hΩ wN hb hbC 0
  convert! (wN.add wbN).memW1p using 1
  funext x
  dsimp [b]
  ring

/-- Once the tangential first derivative has gained two Sobolev orders,
the original graph equation forces the same gain for the normal derivative.
The result concerns every supplied actual weak-gradient witness, by true
distributional uniqueness rather than by choosing artificial higher jets. -/
theorem graph_normal_gradient_memW12 {Ω : Set E} (hΩ : IsOpen Ω)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 3 χ) (hc : HasCompactSupport χ)
    {u : E → ℝ} (w : DeGiorgi.MemW1pWitness 2 u Ω)
    (wt : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x 0) Ω)
    (wn : DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x 1) Ω)
    (hwt : ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => wt.weakGrad x i) Ω)
    {g : E → ℝ} (hg : DeGiorgi.MemW1p 2 g Ω)
    (heq : ∀ φ, DeGiorgi.MemH01 φ Ω →
      ∀ wφ : DeGiorgi.MemW1pWitness 2 φ Ω,
      (∫ x in Ω, ⟪graphCoefficientField χ x (w.weakGrad x),wφ.weakGrad x⟫_ℝ) =
        ∫ x in Ω, g x*φ x) :
    ∀ i : Fin 2, DeGiorgi.MemW1p 2 (fun x => wn.weakGrad x i) Ω := by
  have hVx := weak_mixed_partial_commute (w.isWeakGrad 1) (w.isWeakGrad 0) (wt.isWeakGrad 1)
  have hscalar : ∀ φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω,
        (w.weakGrad x 0-deriv χ (x 0)*w.weakGrad x 1)*
          (fderiv ℝ φ x) (EuclideanSpace.single 0 1) +
        (-deriv χ (x 0)*w.weakGrad x 0+(1+deriv χ (x 0)^2)*w.weakGrad x 1)*
          (fderiv ℝ φ x) (EuclideanSpace.single 1 1)) = ∫ x in Ω, g x*φ x := by
    intro φ hφ hφc hφs
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have h := heq φ (compactC1_memH01_generic hΩ hφ1 hφc hφs)
      (compactC1SobolevWitness hΩ hφ1 hφc)
    refine (integral_congr_ae ?_).trans h
    filter_upwards [] with x
    rw [coefficientPlane_inner]
    obtain ⟨h₀,h₁⟩ := graphCoefficientCLM_coordinates (deriv χ (x 0)) (w.weakGrad x)
    simp only [graphCoefficientField,compactC1SobolevWitness,WithLp.ofLp_toLp,h₀,h₁]
  have ha2 : ContDiff ℝ 2 (deriv χ) := hχ.deriv'
  have ha1 : ContDiff ℝ 1 (deriv χ) := ha2.of_le (by norm_num)
  obtain ⟨hYY,hVy⟩ := graph_normal_weak_derivative hΩ ha1 hc.deriv
    (w.weakGrad_component_memLp 0) (w.weakGrad_component_memLp 1)
    (wt.weakGrad_component_memLp 0) (wt.weakGrad_component_memLp 1) hg.1
    (wt.isWeakGrad 0) hVx (wt.isWeakGrad 1) hscalar
  have hYYW := graph_normal_formula_memW12 hΩ ha2 hc.deriv hg (hwt 0) wn.memW1p (hwt 1)
  intro i
  fin_cases i
  · exact memW12_congr_ae (hwt 1) (hVx.ae_eq hΩ (wn.isWeakGrad 0)
      ((wt.weakGrad_component_memLp 1).locallyIntegrable (by norm_num))
      ((wn.weakGrad_component_memLp 0).locallyIntegrable (by norm_num)))
  · exact memW12_congr_ae hYYW (hVy.ae_eq hΩ (wn.isWeakGrad 1)
      (hYY.locallyIntegrable (by norm_num))
      ((wn.weakGrad_component_memLp 1).locallyIntegrable (by norm_num)))

end RadialPower.ProjectionBoundaryRegularity
