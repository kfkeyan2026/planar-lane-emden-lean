import PaperGraphNormalTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace PlanarPDE
open PlanarPDE.AllPathSourceRobin
open RadialPower.ProjectedLinear
open scoped Topology RealInnerProductSpace
namespace PlanarArxiv.BoundaryFlux
local notation "E" => PlanarPDE.Plane

/-- Interior graph inequalities extend to chart endpoints by continuity
of the actual flux integrand. -/
theorem graphOutwardNonnegative_of_Ioo {Ω : Set E} {F : E→E}
    (hF : ContinuousOn F (frontier Ω))
    (hn : ∀A : BoundaryGaussChart Ω,∀s∈Ioo A.left A.right,
      0 ≤ A.boundaryFluxIntegrand F s) : GraphOutwardNonnegative Ω F := by
  intro A s hs
  have he := closure_Ioo A.left_lt_right.ne
  exact le_on_closure (hn A) continuousOn_const
    (by rw [he]; exact A.boundaryFluxIntegrand_continuousOn hF) (by rwa [he])

/-- Order of true outward normal flux implies order for the same actual
Gauss functional. -/
theorem gauss_flux_mono_graph {D : Domain} (Γ : BoundaryGaussFunctional D)
    (hΓ : ∀F : E→E,ContinuousOn F (frontier D.region) →
      GraphOutwardNonnegative D.region F → 0 ≤ Γ.flux F)
    {F G : E→E} (hF : ContinuousOn F (frontier D.region))
    (hG : ContinuousOn G (frontier D.region))
    (hle : ∀A : BoundaryGaussChart D.region,∀s∈Ioo A.left A.right,
      ⟪F (A.chart (s,0)),graphUnitNormal A s⟫_ℝ ≤
        ⟪G (A.chart (s,0)),graphUnitNormal A s⟫_ℝ) :
    Γ.flux F ≤ Γ.flux G := by
  have hh := hΓ (fun x=>G x-F x) (hG.sub hF)
    (graphOutwardNonnegative_of_Ioo (hG.sub hF) (by
      intro A s hs
      have hi := inner_graphUnitNormal_eq_flux A (fun x=>G x-F x) s
      have hp : 0 ≤ ⟪G (A.chart (s,0))-F (A.chart (s,0)),graphUnitNormal A s⟫_ℝ := by
        rw [inner_sub_left]
        exact sub_nonneg.mpr (hle A s hs)
      rw [hi] at hp
      exact (mul_nonneg_iff_of_pos_left (tangentCos_pos _)).mp hp))
  rw [Γ.sub hG hF] at hh
  linarith

theorem gauss_flux_identity_positive (D : Domain) (Γ : BoundaryGaussFunctional D) :
    0<Γ.flux (fun x:E=>x) := by
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  have hd : planarDivergence (fun x:E=>x)=fun _=>2 := by
    funext x
    norm_num [planarDivergence]
  have hi : IntegrableOn (planarDivergence (fun x:E=>x)) D.region := by
    rw [hd]
    exact integrable_const 2
  rw [←Γ.gauss (F:=fun x:E=>x) continuousOn_id contDiffOn_id hi,hd,integral_const]
  have hm : 0<(volume D.region).toReal := ENNReal.toReal_pos
    (D.isOpen.measure_pos volume D.nonempty).ne'
    (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  simpa only [measureReal_def,Measure.restrict_apply_univ,smul_eq_mul] using
    mul_pos hm (by norm_num : (0:ℝ)<2)

/-- A uniformly outward field has strictly positive flux for the same
actual monotone Gauss functional. -/
theorem gauss_flux_positive_of_outward {D : Domain} (Γ : BoundaryGaussFunctional D)
    (hΓ : ∀F : E→E,ContinuousOn F (frontier D.region) →
      GraphOutwardNonnegative D.region F → 0 ≤ Γ.flux F)
    {X : E→E} (hX : ContinuousOn X (frontier D.region))
    {c : ℝ} (hc : 0<c)
    (hout : ∀A : BoundaryGaussChart D.region,∀s∈Ioo A.left A.right,
      c ≤ ⟪X (A.chart (s,0)),graphUnitNormal A s⟫_ℝ) :
    0<Γ.flux X := by
  obtain ⟨R,hR,hbound⟩ := D.compact.isBounded.exists_pos_norm_le
  have hle := gauss_flux_mono_graph Γ hΓ
    (show ContinuousOn (fun x:E=>(c/R)•x) (frontier D.region) from
      (show Continuous (fun x:E=>(c/R)•x) by fun_prop).continuousOn) hX (by
      intro A s hs
      rw [real_inner_smul_left]
      have hn : ⟪A.chart (s,0),graphUnitNormal A s⟫_ℝ ≤ R := by
        calc
          _ ≤ ‖A.chart (s,0)‖*‖graphUnitNormal A s‖ := real_inner_le_norm _ _
          _ ≤ R := by
            rw [graphUnitNormal_norm,mul_one]
            exact hbound _ (frontier_subset_closure (A.bottom_mem_frontier (Ioo_subset_Icc_self hs)))
      calc
        _ ≤ (c/R)*R := mul_le_mul_of_nonneg_left hn (div_nonneg hc.le hR.le)
        _ = c := div_mul_cancel₀ _ hR.ne'
        _ ≤ _ := hout A s hs)
  rw [Γ.smul] at hle
  exact (mul_pos (div_pos hc hR) (gauss_flux_identity_positive D Γ)).trans_le hle

end PlanarArxiv.BoundaryFlux
