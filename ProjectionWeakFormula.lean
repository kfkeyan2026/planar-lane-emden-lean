import ProjectionWeakDecomposition
import ProjectionWeakLogData
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace RadialPower.ProjectionWeak

theorem isH01Poisson_of_harmonic_replacement {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {u h : Plane → ℝ} (hu : ContDiff ℝ 2 u) (hh : IsWeakHarmonic Ω h)
    (htrace : DeGiorgi.MemH01 (fun x => h x-u x) Ω) :
    IsH01Poisson Ω (fun x => -Laplacian.laplacian u x) (fun x => u x-h x) := by
  have hc : Continuous (Laplacian.laplacian u) :=
    continuous_iff_continuousAt.mpr fun _ => hu.contDiffAt.continuousAt_laplacian
  have hf := continuous_memLp_two_bounded hΩ hΩb hc.neg
  obtain ⟨hP,hEq⟩ := harmonic_replacement_difference_poisson hΩ hΩb hu hh htrace
  exact isH01Poisson_of_compact_tests hΩ hf hP hEq

end RadialPower.ProjectionWeak

namespace RadialPower.ProjectionCell
open ProjectionSpatial ProjectionTail ProjectionWeak

/-- The literal projection formulas hold for genuine variational Dirichlet
projections, with actual weak harmonic error functions and actual lifted traces.
No classical representative or global Schauder bound is asserted here. -/
theorem actual_weak_projection_formula {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {p κ s : ℝ} (a : PowerSolution p (κ*p) s) (hp : 1 < p) (hq : 1 < κ*p)
    (ell : ℝ) (ξ : Plane) {d : ℝ} (hd : 0 < d) (hball : Metric.ball ξ d ⊆ Ω) :
    let L := p*concentrationRate κ+ell
    let A := amplitudeU p (κ*p) L
    let B := amplitudeV p (κ*p) L
    let δ := Real.exp (-L)
    let U := fun x : Plane => (A/(κ*p))*((κ*p)+a.u (δ⁻¹*‖x-ξ‖))
    let V := fun x : Plane => (B/p)*(p+a.v (δ⁻¹*‖x-ξ‖))
    ∃ H RU RV : Plane → ℝ,
      IsWeakHarmonic Ω H ∧ IsWeakHarmonic Ω RU ∧ IsWeakHarmonic Ω RV ∧
      DeGiorgi.MemH01 (fun x => H x-logBoundaryDatum ξ d hd x) Ω ∧
      DeGiorgi.MemH01 (fun x => RU x-exteriorCutoff ξ d hd x*physicalRemainderU a ell ξ x) Ω ∧
      DeGiorgi.MemH01 (fun x => RV x-exteriorCutoff ξ d hd x*physicalRemainderV a ell ξ x) Ω ∧
      IsH01Poisson Ω (fun x => (max (V x) 0)^p)
        (fun x => (A/(κ*p))*(a.u (δ⁻¹*‖x-ξ‖)-tailC a+massA a*L-
          2*Real.pi*massA a*H x)-RU x) ∧
      IsH01Poisson Ω (fun x => (max (U x) 0)^(κ*p))
        (fun x => (B/p)*(a.v (δ⁻¹*‖x-ξ‖)-tailD a+massB a*L-
          2*Real.pi*massB a*H x)-RV x) := by
  dsimp only
  let L := p*concentrationRate κ+ell
  let A := amplitudeU p (κ*p) L
  let B := amplitudeV p (κ*p) L
  let U := fun x : Plane => (A/(κ*p))*((κ*p)+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖))
  let V := fun x : Plane => (B/p)*(p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))
  obtain ⟨H,hH,hHg,_,_⟩ := weak_logarithmic_replacement_exists hΩ hΩb ξ hd hball
  obtain ⟨RU,RV,hRU,hRV,hRUF,hRVG,_,_⟩ :=
    weak_physical_remainders_replacements hΩ hΩb a hp hq ell ξ hd hball
  obtain ⟨hF,hG,_,_⟩ := physical_remainders_lifting hΩ a hp hq ell ξ hd hball
  obtain ⟨hU,hV,hsource⟩ := actual_defined_physical_cells a hp hq L ξ
  have hcb : Metric.closedBall ξ (d/2) ⊆ Ω :=
    (Metric.closedBall_subset_ball (by linarith : d/2 < d)).trans hball
  have hdist (x : Plane) (hx : x ∈ (Metric.closedBall ξ (d/2))ᶜ) : d/2 ≤ ‖x-ξ‖ := by
    have : d/2 < ‖x-ξ‖ := by
      simpa only [Set.mem_compl_iff,Metric.mem_closedBall,dist_eq_norm,not_le] using hx
    exact this.le
  have hdecU := weak_replacement_decomposition hΩ hΩb
    (hU.of_le (by norm_num : (1:WithTop ℕ∞)≤2))
    (logBoundaryDatum_contDiff ξ hd 1) (hF.of_le (by norm_num : (1:WithTop ℕ∞)≤3))
    ((A/(κ*p))*(2*Real.pi*massA a)) ((A/(κ*p))*((κ*p)+tailC a-massA a*L)) hcb
    (fun x hx => (physical_cells_boundary_decomposition a ell ξ hd (hdist x hx)).1)
    hH hRU hHg hRUF
  have hdecV := weak_replacement_decomposition hΩ hΩb
    (hV.of_le (by norm_num : (1:WithTop ℕ∞)≤2))
    (logBoundaryDatum_contDiff ξ hd 1) (hG.of_le (by norm_num : (1:WithTop ℕ∞)≤3))
    ((B/p)*(2*Real.pi*massB a)) ((B/p)*(p+tailD a-massB a*L)) hcb
    (fun x hx => (physical_cells_boundary_decomposition a ell ξ hd (hdist x hx)).2)
    hH hRV hHg hRVG
  have hPU := isH01Poisson_of_harmonic_replacement hΩ hΩb hU hdecU.1 hdecU.2
  have hPV := isH01Poisson_of_harmonic_replacement hΩ hΩb hV hdecV.1 hdecV.2
  have heU : (fun x => -Laplacian.laplacian U x) = (fun x => (max (V x) 0)^p) :=
    funext fun x => (hsource x).1
  have heV : (fun x => -Laplacian.laplacian V x) = (fun x => (max (U x) 0)^(κ*p)) :=
    funext fun x => (hsource x).2
  rw [heU] at hPU
  rw [heV] at hPV
  refine ⟨H,RU,RV,hH,hRU,hRV,hHg,hRUF,hRVG,?_,?_⟩
  · convert hPU using 1
    ext x
    dsimp [U,A,L]
    ring
  · convert hPV using 1
    ext x
    dsimp [V,B,L]
    ring

end RadialPower.ProjectionCell

#print axioms RadialPower.ProjectionWeak.isH01Poisson_of_harmonic_replacement
#print axioms RadialPower.ProjectionCell.actual_weak_projection_formula
