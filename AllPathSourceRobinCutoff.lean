import NormalizedBoundaryActualDensity
import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.AllPathSourceRobin
open NormalizedBoundary

/-- A fixed interior cutoff is genuinely constructed from the domain and
strip width. Its support is compact inside the original domain. -/
theorem interior_source_cutoff (D : Domain) {δ : ℝ} (hδ : 0 < δ) :
    ∃ χ : Plane → ℝ, Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D.region ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      ∀ x ∈ closure D.region, δ ≤ infDist x (frontier D.region) → χ x = 1 := by
  let K := closure D.region ∩ {x | δ ≤ infDist x (frontier D.region)}
  have hK : IsCompact K := D.compact.inter_right
    (isClosed_le continuous_const (continuous_infDist_pt (frontier D.region)))
  have hsub : K ⊆ D.region := by
    intro x hx
    by_contra hn
    have hxF := mem_frontier_of_not_mem D hx.1 hn
    have he : infDist x (frontier D.region) = 0 := infDist_zero_of_mem hxF
    have hd : δ ≤ infDist x (frontier D.region) := hx.2
    rw [he] at hd
    exact hδ.not_ge hd
  obtain ⟨χ,hone,hcompact,hsupport,hvalues⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK D.isOpen hsub
  refine ⟨χ,χ.continuous,hcompact,hsupport,hvalues,?_⟩
  intro x hx hd
  exact hone ⟨hx,hd⟩

/-- Fixed geometric cutoff and genuine normalized nonlinear source data.
The boundary remainder is bounded by a domain-only constant for both
components, every solution, and every positive power. -/
theorem actual_normalized_source_cutoff_data (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x) :
    ∃ δ γ : ℝ, 0 < δ ∧ 0 < γ ∧ ∃ χ : Plane → ℝ,
      Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ D.region ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ closure D.region, δ ≤ infDist x (frontier D.region) → χ x = 1) ∧
      ∀ p q : ℝ, 2 ≤ p → 2 ≤ q → ∀ S : Solution D p q,
      ∀ w : Plane → ℝ, (w = S.u ∨ w = S.v) → ∀ b : ℝ, 0 < b →
        let m := ∫ x in D.region,(w x)^b
        let f := fun x => (w x)^b/m
        0 < m ∧ ContinuousOn f (closure D.region) ∧
        MemLp f ∞ (volume.restrict D.region) ∧ IntegrableOn f D.region ∧
        (∫ x in D.region,f x) = 1 ∧
        (∀ x ∈ D.region, 0 ≤ f x) ∧
        (∀ x ∈ D.region, |(1-χ x)*f x| ≤ γ⁻¹) := by
  obtain ⟨δ,γ,C,hδ,hγ,_hC,_hδ1,hbounds⟩ := actual_normalized_power_boundary_bounds D hg
  obtain ⟨χ,hχ,hcompact,hsupport,hvalues,hone⟩ := interior_source_cutoff D hδ
  refine ⟨δ,γ,hδ,hγ,χ,hχ,hcompact,hsupport,hvalues,hone,?_⟩
  intro p q hp hq S w hw b hb
  let m := ∫ x in D.region,(w x)^b
  let f := fun x => (w x)^b/m
  have hwc : ContinuousOn w (closure D.region) := by
    rcases hw with rfl | rfl
    · exact S.continuous_u
    · exact S.continuous_v
  have hwp : ∀ x ∈ D.region, 0 < w x := by
    rcases hw with rfl | rfl
    · exact S.positive_u
    · exact S.positive_v
  have hdata := hbounds p q hp hq S w hw b hb
  have hm : 0 < m := hdata.2.1
  have hfc : ContinuousOn f (closure D.region) :=
    (hwc.rpow_const (fun _ _ => Or.inr hb.le)).div_const m
  have hfi : IntegrableOn f D.region := hdata.1.div_const m
  have hf0 (x : Plane) (hx : x ∈ D.region) : 0 ≤ f x :=
    div_nonneg (Real.rpow_nonneg (hwp x hx).le b) hm.le
  have hfm : MemLp f ∞ (volume.restrict D.region) := by
    obtain ⟨B,hB⟩ := D.compact.exists_bound_of_continuousOn hfc
    apply memLp_top_of_bound
      ((hfc.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet) B
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact hB x (subset_closure hx)
  refine ⟨hm,hfc,hfm,hfi,?_,hf0,?_⟩
  · change (∫ x in D.region,(w x)^b/m) = 1
    simp only [div_eq_mul_inv]
    rw [integral_mul_const]
    exact mul_inv_cancel₀ hm.ne'
  · intro x hx
    by_cases hd : δ ≤ infDist x (frontier D.region)
    · rw [hone x (subset_closure hx) hd]
      simp only [sub_self,zero_mul,abs_zero]
      positivity
    · have hnear : x ∈ interiorBoundaryLayer D.region (2*δ) :=
        ⟨hx,(lt_of_not_ge hd).trans (by linarith)⟩
      have hfγ : f x ≤ γ⁻¹ := hdata.2.2.1 x hnear
      have hres0 : 0 ≤ (1-χ x)*f x := mul_nonneg (sub_nonneg.mpr (hvalues x).2) (hf0 x hx)
      rw [abs_of_nonneg hres0]
      exact (mul_le_mul_of_nonneg_right (by linarith [(hvalues x).1] : 1-χ x ≤ 1)
        (hf0 x hx)).trans (by simpa only [one_mul] using hfγ)

end PlanarPDE.AllPathSourceRobin
