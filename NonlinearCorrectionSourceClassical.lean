import NonlinearActualInnerSourceW22

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.NonlinearFixedPoint
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem max_rpow_contDiff_two {p:ℝ} (hp:2<p) : ContDiff ℝ 2 (fun t:ℝ=>(max t 0)^p) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hh := (PowerParameter.positivePowerLog_contDiffAt 2 0
    (x:=(t,p)) (by simpa)).comp t (contDiffAt_id.prodMk contDiffAt_const)
  have he : (fun t:ℝ=>PowerParameter.positivePowerLog 0 (t,p))=
      (fun t:ℝ=>(max t 0)^p) := funext (positivePowerLog_zero_eq_max_rpow (by linarith))
  change ContDiffAt ℝ 2 (fun t:ℝ=>PowerParameter.positivePowerLog 0 (t,p)) t at hh
  rwa [he] at hh

/-- The same nonlinear correction satisfies the literal residual/increment/
multiplier equation, with a true C2 source. Positivity is required only of
the already constructed projected background and is proved internally. -/
theorem actual_nonlinear_correction_source_C2 {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)} {d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K}
    {χ:ℝ→ℝ} {η C:ℝ} (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hp:2<d.p) (hq:2<d.κ*d.p)
    (a:ActualNonlinearCorrection d χ η C) :
    let SU:=fun x:E=>-d.residualU x+
      ((max (d.sumV x+a.ψ x) 0)^d.p-(max (d.sumV x) 0)^d.p)+∑j,a.c j*d.testingWeight χ j x
    let SV:=fun x:E=>-d.residualV x+
      ((max (d.sumU x+a.φ x) 0)^(d.κ*d.p)-(max (d.sumU x) 0)^(d.κ*d.p))+∑j,a.c j*d.testingWeight χ j x
    ContDiffOn ℝ 2 SU Ω ∧ ContDiffOn ℝ 2 SV Ω ∧
      ∀x∈Ω,-Laplacian.laplacian a.φ x=SU x ∧ -Laplacian.laplacian a.ψ x=SV x := by
  intro SU SV
  obtain ⟨hUc,hVc,hEq⟩ := actual_nonlinear_correction_classical (hχ.of_le (by norm_num)) hnear a
  obtain ⟨hφ,hψ⟩ := actual_nonlinear_correction_interior_C2 (hχ.of_le (by norm_num)) hnear a
  have hU:ContDiffOn ℝ 2 d.sumU Ω :=
    (ContDiffOn.sum (fun j _=>(d.hspec j).2.2.1)).mono subset_closure
  have hV:ContDiffOn ℝ 2 d.sumV Ω :=
    (ContDiffOn.sum (fun j _=>(d.hspec j).2.2.2.1)).mono subset_closure
  have hnon:=actual_projected_sums_nonnegative hΩ hb hgraph d.p d.κ d.hp d.hq
    d.ξ d.z d.RU d.RV d.hspec
  have hnU (x:E) (hx:x∈Ω) : 0≤d.sumU x := (hnon x (subset_closure hx)).1
  have hnV (x:E) (hx:x∈Ω) : 0≤d.sumV x := (hnon x (subset_closure hx)).2.1
  let Q:=fun x:E=>∑j,a.c j*d.testingWeight χ j x
  have hQ:ContDiff ℝ 2 Q := ContDiff.sum (fun j _=>
    (contDiff_const (c:=a.c j)).mul (translationTestingWeight_contDiff hχ hnear _ _ _))
  have hSUC:ContDiffOn ℝ 2
      (fun x:E=>(max (d.sumV x+a.ψ x) 0)^d.p-
        (∑j,(max (matchedCellV d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^d.p)+Q x) Ω :=
    (((max_rpow_contDiff_two hp).comp_contDiffOn hVc).sub
      (ContDiffOn.sum (fun j _=>((max_rpow_contDiff_two hp).comp
        (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).2).contDiffOn))).add hQ.contDiffOn
  have hSVC:ContDiffOn ℝ 2
      (fun x:E=>(max (d.sumU x+a.φ x) 0)^(d.κ*d.p)-
        (∑j,(max (matchedCellU d.p d.κ d.hp d.hq d.ξ d.z j x) 0)^(d.κ*d.p))+Q x) Ω :=
    (((max_rpow_contDiff_two hq).comp_contDiffOn hUc).sub
      (ContDiffOn.sum (fun j _=>((max_rpow_contDiff_two hq).comp
        (matched_cells_contDiff_two d.p d.κ d.hp d.hq d.ξ d.z j).1).contDiffOn))).add hQ.contDiffOn
  refine ⟨hSUC.congr ?_,hSVC.congr ?_,?_⟩
  · intro x hx
    dsimp [SU,ActualLinearBackground.residualU,Q]
    rw [max_eq_left (hnV x hx)]
    ring
  · intro x hx
    dsimp [SV,ActualLinearBackground.residualV,Q]
    rw [max_eq_left (hnU x hx)]
    ring
  · intro x hx
    have hAddU := (hU.contDiffAt (hΩ.mem_nhds hx)).laplacian_add (hφ.contDiffAt (hΩ.mem_nhds hx))
    have hAddV := (hV.contDiffAt (hΩ.mem_nhds hx)).laplacian_add (hψ.contDiffAt (hΩ.mem_nhds hx))
    obtain ⟨heU,heV⟩ := hEq x hx
    have hrU := d.residual_eq_original.1 hx
    have hrV := d.residual_eq_original.2 hx
    change d.residualU x= -Laplacian.laplacian d.sumU x-(d.sumV x)^d.p at hrU
    change d.residualV x= -Laplacian.laplacian d.sumV x-(d.sumU x)^(d.κ*d.p) at hrV
    change Laplacian.laplacian (fun y=>d.sumU y+a.φ y) x= _ at hAddU
    change Laplacian.laplacian (fun y=>d.sumV y+a.ψ y) x= _ at hAddV
    rw [hAddU] at heU
    rw [hAddV] at heV
    constructor
    · dsimp [SU]
      rw [max_eq_left (hnV x hx),hrU]
      linarith only [heU]
    · dsimp [SV]
      rw [max_eq_left (hnU x hx),hrV]
      linarith only [heV]

end RadialPower.NonlinearFixedPoint
