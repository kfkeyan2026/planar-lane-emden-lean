import AllPathSourceRobinNormalizedPoisson
import AllPathSourceRobinNestedCutoff
import AllPathSourceRobinCutoffDecomposition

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

/-- A fixed compact boundary strip and a new interior cutoff are selected
before every PDE parameter. The actual solutions on that strip are
bounded by their own source masses, using the old cutoff decomposition. -/
theorem actual_boundary_strip_source_data (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∃ χ : Plane → ℝ,
      Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D.region ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      let K := closure D.region ∩ {x | infDist x (frontier D.region) ≤ ε}
      IsCompact K ∧ (∀ x ∈ D.region, x ∉ K → χ x = 1) ∧
      ∀ p q : ℝ, 2 ≤ p → 2 ≤ q → ∀ Z : Solution D p q,
      ∀ x ∈ K,
        |Z.u x| ≤ C*(∫ y in D.region,(Z.v y)^p) ∧
        |Z.v x| ≤ C*(∫ y in D.region,(Z.u y)^q) := by
  have hg2 : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x := by
    intro x hx
    obtain ⟨e,a,ψ,I,W,c,hW,hI,hψ,hc,hG,hx,hΩ⟩ := hg x hx
    exact ⟨e,a,ψ,I,W,c,hW,hI,hψ.of_le (by norm_num),hc,hG,hx,hΩ⟩
  obtain ⟨δ,γ,_hδ,hγ,χ₀,hχ₀,hcompact₀,hsupport₀,_hvalues₀,_hone₀,hsource⟩ :=
    actual_normalized_source_cutoff_data D hg2
  obtain ⟨ε,hε,χ,hχ,hcompact,hsupport,hvalues,hK,hsep,_hone,hzero⟩ :=
    boundary_strip_source_cutoff D χ₀ hcompact₀ hsupport₀
  let K := closure D.region ∩ {x | infDist x (frontier D.region) ≤ ε}
  obtain ⟨A,hA,hbound⟩ := solution_value_on_separated_compact D.isOpen
    (D.compact.isBounded.subset subset_closure) hg hK inter_subset_left
    χ₀ hχ₀ hcompact₀ hsupport₀ hsep
  let C := A*(γ⁻¹+1)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hnormalized (f Q : Plane → ℝ)
      (hf : ContinuousOn f (closure D.region)) (hfi : IntegrableOn f D.region)
      (hmass : (∫ x in D.region,f x) = 1) (hf0 : ∀ x ∈ D.region, 0 ≤ f x)
      (hres : ∀ x ∈ D.region, |(1-χ₀ x)*f x| ≤ γ⁻¹)
      (hP : IsH01Poisson D.region f Q) (hQ : ContinuousOn Q (closure D.region)) :
      ∀ x ∈ K, |Q x| ≤ C := by
    obtain ⟨H,hH⟩ := D.compact.exists_bound_of_continuousOn hf
    have hfbound : ∀ᵐ x ∂volume.restrict D.region, |f x| ≤ max H 0 := by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact (hH x (subset_closure hx)).trans (le_max_left _ _)
    have hrem : ∀ᵐ x ∂volume.restrict D.region, |(1-χ₀ x)*f x| ≤ γ⁻¹ :=
      (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => hres x hx
    have hQb := hbound f hfi.aestronglyMeasurable (max H 0) (le_max_right _ _)
      hfbound γ⁻¹ (inv_nonneg.mpr hγ.le) hrem Q hP hQ
    have hI : (∫ x in D.region,|f x|) = 1 := by
      rw [← hmass]
      apply integral_congr_ae
      exact (ae_restrict_mem D.isOpen.measurableSet).mono fun x hx => abs_of_nonneg (hf0 x hx)
    intro x hx
    simpa only [hI,C] using hQb x hx
  refine ⟨ε,C,hε,hC,χ,hχ,hcompact,hsupport,hvalues,hK,?_,?_⟩
  · intro x hx hn
    have hh := hzero ⟨hx,hn⟩
    change 1-χ x = 0 at hh
    linarith
  · intro p q hp hq Z x hx
    let α := ∫ y in D.region,(Z.v y)^p
    let β := ∫ y in D.region,(Z.u y)^q
    obtain ⟨ha,hfc,_hfLp,hfi,hfm,hf0,hfr⟩ :=
      hsource p q hp hq Z Z.v (Or.inr rfl) p (by linarith)
    obtain ⟨hb,hgc,_hgLp,hgi,hgm,hg0,hgr⟩ :=
      hsource p q hp hq Z Z.u (Or.inl rfl) q (by linarith)
    obtain ⟨hPu,hPv,huc,hvc,_hu0,_hv0⟩ := actual_solution_rescaled_poisson D hg hp hq Z α β
    have hU := hnormalized _ _ hfc hfi hfm hf0 hfr hPu huc.continuousOn x hx
    have hV := hnormalized _ _ hgc hgi hgm hg0 hgr hPv hvc.continuousOn x hx
    rw [abs_div,abs_of_pos (show 0 < α from ha)] at hU
    rw [abs_div,abs_of_pos (show 0 < β from hb)] at hV
    exact ⟨(div_le_iff₀ ha).mp hU,(div_le_iff₀ hb).mp hV⟩

end PlanarPDE.AllPathSourceRobin
