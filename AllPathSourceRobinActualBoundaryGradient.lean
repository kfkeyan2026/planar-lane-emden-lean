import AllPathSourceRobinNormalizedPoisson
import AllPathSourceRobinBoundarySplit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open NormalizedBoundary RadialPower.ProjectionWeak
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

private theorem unscale_closed_gradient {Ω : Set Plane} {u : Plane → ℝ}
    {m C : ℝ} (hm : 0 < m)
    (hu : ContDiffOn ℝ 1 (fun x => u x/m) (closure Ω))
    {x : Plane} (hx : x ∈ closure Ω) (hxd : UniqueDiffWithinAt ℝ (closure Ω) x)
    (hb : ‖fderivWithin ℝ (fun y => u y/m) (closure Ω) x‖ ≤ C) :
    ‖fderivWithin ℝ u (closure Ω) x‖ ≤ C*m := by
  have he : u = fun y => m*(u y/m) := by
    ext y
    field_simp
  conv_lhs => rw [he]
  rw [fderivWithin_const_mul hxd (hu.differentiableOn (by norm_num) x hx),norm_smul,
    Real.norm_eq_abs,abs_of_pos hm]
  simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb hm.le

/-- Domain-only boundary gradient bounds for every actual positive
solution. The fixed cutoff, normalized boundary density, true Poisson
equations, residual inverse, and interior Green part are all constructed
internally. In particular there is no energy or Pohozaev assumption. -/
theorem actual_boundary_gradient_mass_bound (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃ C : ℝ, 0 < C ∧ ∀ p q : ℝ, 2 ≤ p → 2 ≤ q → ∀ Z : Solution D p q,
      ContDiffOn ℝ 1 Z.u (closure D.region) ∧
      ContDiffOn ℝ 1 Z.v (closure D.region) ∧
      ∀ x ∈ frontier D.region,
        ‖fderivWithin ℝ Z.u (closure D.region) x‖ ≤
          C*(∫ y in D.region,(Z.v y)^p) ∧
        ‖fderivWithin ℝ Z.v (closure D.region) x‖ ≤
          C*(∫ y in D.region,(Z.u y)^q) := by
  have hg2 : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x := by
    intro x hx
    obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hG,hx,hΩ⟩ := hg x hx
    exact ⟨e,a,ψ,I,W,c,hW,hI,hψ.of_le (by norm_num),hc,hG,hx,hΩ⟩
  obtain ⟨δ,γ,_hδ,hγ,χ,hχ,hcompact,hsupport,_hvalues,_hone,hsource⟩ :=
    actual_normalized_source_cutoff_data D hg2
  obtain ⟨A,hA,hbound⟩ := boundary_gradient_of_cutoff_residual D.isOpen
    (D.compact.isBounded.subset subset_closure) hg χ hχ hcompact hsupport
  let C := A*(γ⁻¹+1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hnormalized (f Q : Plane → ℝ)
      (hf : ContinuousOn f (closure D.region)) (hfi : IntegrableOn f D.region)
      (hmass : (∫ x in D.region,f x) = 1) (hf0 : ∀ x ∈ D.region, 0 ≤ f x)
      (hres : ∀ x ∈ D.region, |(1-χ x)*f x| ≤ γ⁻¹)
      (hP : IsH01Poisson D.region f Q) (hQ : ContinuousOn Q (closure D.region)) :
      ContDiffOn ℝ 1 Q (closure D.region) ∧
      ∀ x ∈ frontier D.region, ‖fderivWithin ℝ Q (closure D.region) x‖ ≤ C := by
    obtain ⟨H,hH⟩ := D.compact.exists_bound_of_continuousOn hf
    have hfbound : ∀ᵐ x ∂volume.restrict D.region, |f x| ≤ max H 0 := by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact (hH x (subset_closure hx)).trans (le_max_left _ _)
    have hrem : ∀ᵐ x ∂volume.restrict D.region, |(1-χ x)*f x| ≤ γ⁻¹ :=
      (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => hres x hx
    obtain ⟨hQc,hQb⟩ := hbound f hfi.aestronglyMeasurable (max H 0) (le_max_right _ _)
      hfbound γ⁻¹ (inv_nonneg.mpr hγ.le) hrem Q hP hQ
    have hI : (∫ x in D.region,|f x|) = 1 := by
      rw [← hmass]
      apply integral_congr_ae
      exact (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => abs_of_nonneg (hf0 x hx)
    refine ⟨hQc,?_⟩
    intro x hx
    simpa only [hI,C] using hQb x hx
  refine ⟨C,hC,?_⟩
  intro p q hp hq Z
  let α := ∫ x in D.region,(Z.v x)^p
  let β := ∫ x in D.region,(Z.u x)^q
  obtain ⟨ha,hfc,_hfLp,hfi,hfm,hf0,hfr⟩ :=
    hsource p q hp hq Z Z.v (Or.inr rfl) p (by linarith)
  obtain ⟨hb,hgc,_hgLp,hgi,hgm,hg0,hgr⟩ :=
    hsource p q hp hq Z Z.u (Or.inl rfl) q (by linarith)
  obtain ⟨hPu,hPv,huc,hvc,_hu0,_hv0⟩ := actual_solution_rescaled_poisson D hg hp hq Z α β
  obtain ⟨hUC,hUB⟩ := hnormalized _ _ hfc hfi hfm hf0 hfr hPu huc.continuousOn
  obtain ⟨hVC,hVB⟩ := hnormalized _ _ hgc hgi hgm hg0 hgr hPv hvc.continuousOn
  have huEq : Z.u = fun x => α*(Z.u x/α) := by
    ext x
    field_simp [show α ≠ 0 from ha.ne']
  have hvEq : Z.v = fun x => β*(Z.v x/β) := by
    ext x
    field_simp [show β ≠ 0 from hb.ne']
  refine ⟨?_,?_,?_⟩
  · rw [huEq]
    exact contDiffOn_const.mul hUC
  · rw [hvEq]
    exact contDiffOn_const.mul hVC
  · intro x hx
    have hxd := finite_C4_uniqueDiffOn_closure D.isOpen
      (D.compact.isBounded.subset subset_closure) hg x (frontier_subset_closure hx)
    exact ⟨unscale_closed_gradient ha hUC (frontier_subset_closure hx) hxd (hUB x hx),
      unscale_closed_gradient hb hVC (frontier_subset_closure hx) hxd (hVB x hx)⟩

end PlanarPDE.AllPathSourceRobin
