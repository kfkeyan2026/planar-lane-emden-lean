import PdeEnergyActualPotential
import NormalizedBoundaryLocalPoisson
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Regularity
open PlanarPDE PlanarPDE.EnergyGrowth
open RadialPower.SignedGreen RadialPower.SharpSchauder RadialPower.ProjectionWeak
  RadialPower.ProjectedLinear RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The zero-Dirichlet classical solution is dominated by the volume Newton
    potential. The comparison takes place on a bounded open set. -/
theorem classical_dirichlet_le_logarithmic_potential {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ Ω, ‖x-y‖ ≤ D)
    {f u : E → ℝ} (hf : ContinuousOn f (closure Ω))
    (hfpos : ∀ x ∈ Ω, 0 ≤ f x)
    (hf1 : ContDiffOn ℝ 1 f Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (heq : ∀ x ∈ Ω, -Laplacian.laplacian u x = f x)
    (huc : ContinuousOn u (closure Ω)) (huz : EqOn u (fun _ => 0) (frontier Ω)) :
    ∀ x ∈ closure Ω,
      IntegrableOn (fun y => (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) Ω ∧
      u x ≤ ∫ y in Ω, (Real.log (D/‖x-y‖)/(2*Real.pi))*f y := by
  obtain ⟨R,hR,hΩR⟩ := hb.subset_closedBall_lt 0 (0 : E)
  have hclR : closure Ω ⊆ closedBall (0 : E) R := closure_minimal hΩR isClosed_closedBall
  have hfi : IntegrableOn f Ω := (hf.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  obtain ⟨A,hA⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  let M := max A 0
  have hM : 0 ≤ M := le_max_right _ _
  have hfM : ∀ᵐ x ∂volume.restrict Ω, |f x| ≤ M := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    have hh : |f x| ≤ A := by simpa only [Real.norm_eq_abs] using hA x (subset_closure hx)
    exact hh.trans (le_max_left _ _)
  let g := Ω.indicator f
  have hg : Integrable g := (integrable_indicator_iff hΩ.measurableSet).mpr hfi
  have hgs : ∀ᵐ y ∂volume, y ∉ closedBall (0 : E) R → g y = 0 :=
    Eventually.of_forall fun y hy => indicator_of_notMem (fun h => hy (hΩR h)) f
  have hgb : ∀ᵐ y ∂volume, |g y| ≤ M := by
    have he := (ae_restrict_iff' hΩ.measurableSet).mp hfM
    filter_upwards [he] with y hy
    by_cases hym : y ∈ Ω
    · simpa only [g,indicator_of_mem hym] using hy hym
    · simpa only [g,indicator_of_notMem hym,abs_zero] using hM
  obtain ⟨_,_,hnew⟩ := domain_bounded_newton_C1_holder hΩ hR hΩR
    (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨N,hN,hNe,_,_,_⟩ := hnew f
    ((hf.mono subset_closure).aestronglyMeasurable hΩ.measurableSet) M hM hfM
  have hclass := PlanarPDE.NormalizedBoundary.local_continuous_distribution_C1_classical
    hΩ hN.continuous hf1 (by
      intro φ hφ hc hs
      have htest := (newton_extension_laplacian_test hR hg hgs hN hNe
        (hφ.of_le (by norm_cast : (2:ℕ∞ω)≤∞)) hc (hs.trans hΩR)).2.2
      have hz (x : E) (hx : x∉Ω) : Laplacian.laplacian φ x=0 :=
        image_eq_zero_of_notMem_tsupport (fun ht=>hx (hs
          (DifferentialGeometry.Analysis.tsupport_laplacian_subset φ ht)))
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx=>by rw [hz x hx,mul_zero])]
      rw [htest]
      congr 1
      rw [←integral_indicator hΩ.measurableSet]
      apply integral_congr_ae
      exact Eventually.of_forall (fun x=>by
        by_cases hx:x∈Ω <;> simp [g,hx]))
  have hlog (x : E) :
      IntegrableOn (fun y => f y * (-(2*Real.pi)⁻¹*Real.log ‖x-y‖)) Ω ∧
      newtonPotential g x = ∫ y in Ω, f y * (-(2*Real.pi)⁻¹*Real.log ‖x-y‖) := by
    have hi := (newton_minus_common_lifting_eq (isCompact_closedBall (0 : E) R)
      (by norm_num : (0 : ℝ) < 1) hg hgs hgb x).1
    have he : (fun y => g y * (-(2*Real.pi)⁻¹*Real.log ‖x-y‖)) =
        Ω.indicator (fun y => f y * (-(2*Real.pi)⁻¹*Real.log ‖x-y‖)) := by
      funext y
      by_cases hym : y ∈ Ω
      · simp only [g,indicator_of_mem hym]
      · simp only [g,indicator_of_notMem hym,zero_mul]
    refine ⟨(integrable_indicator_iff hΩ.measurableSet).mp (he ▸ hi),?_⟩
    rw [newtonPotential,he,integral_indicator hΩ.measurableSet]
  let C := (Real.log D/(2*Real.pi))*(∫ y in Ω, f y)
  have hid (x : E) (hx : x ∈ closure Ω) :
      IntegrableOn (fun y => (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) Ω ∧
      (∫ y in Ω, (Real.log (D/‖x-y‖)/(2*Real.pi))*f y) = N x+C := by
    obtain ⟨hi,he⟩ := logarithmic_potential_identity hΩ.measurableSet hD hfi x (hlog x).1
    refine ⟨hi,?_⟩
    rw [he,hNe (hclR hx),(hlog x).2]
  have hfront (x : E) (hx : x ∈ frontier Ω) : u x-N x ≤ C := by
    have hn := logarithmic_potential_nonneg hΩ.measurableSet hD hfpos
      (hdiam x (frontier_subset_closure hx))
    rw [(hid x (frontier_subset_closure hx)).2] at hn
    rw [huz hx]
    linarith
  have hbound := DifferentialGeometry.Analysis.le_of_laplacian_nonneg_of_le_frontier
    hb.isCompact_closure (huc.sub hN.continuous.continuousOn).upperSemicontinuousOn
    (fun x hx => (hu.sub hclass.1).contDiffAt (hΩ.mem_nhds (hΩ.interior_eq ▸ hx)))
    (fun x hx => by
      have hx' : x∈Ω := hΩ.interior_eq ▸ hx
      rw [((hu x hx').contDiffAt (hΩ.mem_nhds hx')).laplacian_sub
        ((hclass.1 x hx').contDiffAt (hΩ.mem_nhds hx'))]
      linarith [heq x hx',hclass.2 x hx'])
    hfront
  intro x hx
  refine ⟨(hid x hx).1,?_⟩
  rw [(hid x hx).2]
  have hh := hbound x hx
  change u x-N x ≤ C at hh
  linarith

/-- The constant is fixed by the domain diameter before either exponent or
the positive solution is chosen. Only the original classical PDE is input. -/
theorem actual_solution_logarithmic_potential_bound (D : PlanarPDE.Domain)
    :
    ∃ R : ℝ, 0 < R ∧
      (∀ x ∈ closure D.region, ∀ y ∈ closure D.region, ‖x-y‖ < R) ∧
      ∀ {p q : ℝ}, 1 < p → 1 < q → ∀ s : PlanarPDE.Solution D p q,
      ∀ x ∈ closure D.region,
        (IntegrableOn (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*(s.v y)^p) D.region ∧
          s.u x ≤ ∫ y in D.region, (Real.log (R/‖x-y‖)/(2*Real.pi))*(s.v y)^p) ∧
        (IntegrableOn (fun y => (Real.log (R/‖x-y‖)/(2*Real.pi))*(s.u y)^q) D.region ∧
          s.v x ≤ ∫ y in D.region, (Real.log (R/‖x-y‖)/(2*Real.pi))*(s.u y)^q) := by
  let R := Metric.diam (closure D.region)+1
  have hR : 0 < R := by dsimp [R]; positivity
  have hdiam : ∀ x ∈ closure D.region, ∀ y ∈ closure D.region, ‖x-y‖ < R := by
    intro x hx y hy
    have hh := Metric.dist_le_diam_of_mem D.compact.isBounded hx hy
    rw [dist_eq_norm] at hh
    exact hh.trans_lt (by dsimp [R]; linarith)
  refine ⟨R,hR,hdiam,?_⟩
  intro p q hp hq s x hx
  have hb := D.compact.isBounded.subset subset_closure
  have hu : ContDiffOn ℝ 2 s.u D.region := fun x hx => (s.smooth_u x hx).contDiffWithinAt
  have hv : ContDiffOn ℝ 2 s.v D.region := fun x hx => (s.smooth_v x hx).contDiffWithinAt
  exact ⟨classical_dirichlet_le_logarithmic_potential D.isOpen hb hR
    (fun x hx y hy => (hdiam x hx y (subset_closure hy)).le)
    (s.continuous_v.rpow_const (fun _ _ => Or.inr (by linarith)))
    (fun y hy => Real.rpow_nonneg (s.positive_v y hy).le p)
    ((hv.of_le (by norm_num)).rpow_const_of_ne (fun y hy=>(s.positive_v y hy).ne')) hu s.equation_u s.continuous_u s.boundary_u x hx,
    classical_dirichlet_le_logarithmic_potential D.isOpen hb hR
    (fun x hx y hy => (hdiam x hx y (subset_closure hy)).le)
    (s.continuous_u.rpow_const (fun _ _ => Or.inr (by linarith)))
    (fun y hy => Real.rpow_nonneg (s.positive_u y hy).le q)
    ((hu.of_le (by norm_num)).rpow_const_of_ne (fun y hy=>(s.positive_u y hy).ne')) hv s.equation_v s.continuous_v s.boundary_v x hx⟩

end PlanarArxiv.Regularity
