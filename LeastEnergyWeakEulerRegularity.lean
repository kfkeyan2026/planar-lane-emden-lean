import LeastEnergyEulerScaling
import GreenQuotientOperator
import LinearPoissonC1Regularity
import LinearProjectedPotentialC1
import CentersPositiveSystem
import PDEEnergyDensityBudget

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal
namespace PlanarPDE.LeastEnergy
open RadialPower.ProjectionWeak RadialPower.ProjectedLinear
  RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
  GreenQuotient

/-- The actual bounded-source Dirichlet representative identifies a given
continuous weak solution, including its boundary trace. -/
theorem continuous_weak_dirichlet_C1 (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    {u f : Plane → ℝ} (hu : ContinuousOn u (closure D.region))
    (hf : MemLp f ∞ (volume.restrict D.region))
    (hP : IsH01Poisson D.region f u) :
    ContDiffOn ℝ 1 u (closure D.region) ∧
      ∀ x ∈ frontier D.region, u x = 0 := by
  let hb := D.compact.isBounded.subset subset_closure
  have hs := boundedDirichletRep_spec D.isOpen hb hg f hf
  have he := boundedDirichletRep_eq_of_poisson D.isOpen hb hg f hf hu hP
  refine ⟨hs.1.congr (fun x hx => (he hx).symm), ?_⟩
  intro x hx
  exact (he (frontier_subset_closure hx)).symm.trans (hs.2.2.1 hx)

private theorem nonnegative_continuous_power_memLp (D : Domain)
    {u : Plane → ℝ} {q : ℝ} (hu : ContinuousOn u (closure D.region))
    (hun : ∀ x ∈ D.region, 0 ≤ u x) (hq : 0 ≤ q) :
    MemLp (fun x => (u x)^q) ∞ (volume.restrict D.region) := by
  let : IsFiniteMeasure (volume.restrict D.region) :=
    isFiniteMeasure_restrict.mpr
      (D.compact.isBounded.subset subset_closure).measure_lt_top.ne
  apply EnergyGrowth.bounded_power_source_memLp (L := peak D u)
    ((hu.mono subset_closure).aestronglyMeasurable D.isOpen.measurableSet)
    _ _ hq
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact hun x hx
  · filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    exact le_peak D hu (subset_closure hx)

/-- Nonnegative normalized Euler solutions are strictly positive. The positive
scalings turn the two actual equations into the original cooperative system,
so the already proved strong maximum principle applies. -/
theorem normalized_euler_strict_positive (D : Domain)
    (hconn : IsPreconnected D.region) {p q S : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hS : 0 < S)
    {u v : Plane → ℝ} (hu : ContDiffOn ℝ 2 u D.region)
    (hv : ContDiffOn ℝ 2 v D.region)
    (hun : ∀ x ∈ D.region, 0 ≤ u x) (hvn : ∀ x ∈ D.region, 0 ≤ v x)
    (hU : ∀ x ∈ D.region, -Laplacian.laplacian u x = (v x)^p)
    (hV : ∀ x ∈ D.region,
      -Laplacian.laplacian v x = S^((p+1)/p)*(u x)^q)
    (hnorm : (∫ x in D.region, (u x)^(q+1)) = 1) :
    ∀ x ∈ D.region, 0 < u x ∧ 0 < v x := by
  let t := S^((p+1)/(p*q-1))
  let b := t^(1/p)
  obtain ⟨ht,hb,hbp,hbS,_⟩ := euler_scaling_factors hp hq hS
  change 0 < t at ht
  change 0 < b at hb
  change b^p = t at hbp
  change b*S^((p+1)/p) = t^q at hbS
  have hne : ∃ x ∈ D.region, 0 < u x := by
    by_contra hh
    push Not at hh
    have hz : (fun x => (u x)^(q+1)) =ᵐ[volume.restrict D.region]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      rw [le_antisymm (hh x hx) (hun x hx), Real.zero_rpow (by linarith : q+1 ≠ 0)]
    have hi : (∫ x in D.region, (u x)^(q+1)) = 0 := by
      rw [integral_congr_ae hz, integral_zero]
    linarith
  have hTU : ∀ x ∈ D.region,
      -Laplacian.laplacian (fun y => t*u y) x = (b*v x)^p := by
    intro x hx
    have hl : Laplacian.laplacian (fun y => t*u y) x =
        t*Laplacian.laplacian u x := by
      convert! laplacian_smul t (hu.contDiffAt (D.isOpen.mem_nhds hx)) using 1
    rw [hl, neg_mul_eq_mul_neg, hU x hx, Real.mul_rpow hb.le (hvn x hx), hbp]
  have hTV : ∀ x ∈ D.region,
      -Laplacian.laplacian (fun y => b*v y) x = (t*u x)^q := by
    intro x hx
    have hl : Laplacian.laplacian (fun y => b*v y) x =
        b*Laplacian.laplacian v x := by
      convert! laplacian_smul b (hv.contDiffAt (D.isOpen.mem_nhds hx)) using 1
    rw [hl, neg_mul_eq_mul_neg, hV x hx, Real.mul_rpow ht.le (hun x hx)]
    calc
      b*(S^((p+1)/p)*(u x)^q) = (b*S^((p+1)/p))*(u x)^q := by ring
      _ = t^q*(u x)^q := by rw [hbS]
  have hpos := RadialPower.CenterSelection.nontrivial_nonnegative_lane_emden_positive
    D.isOpen hconn (by linarith : 0 < p) (by linarith : 0 < q)
    (contDiffOn_const.mul hu) (contDiffOn_const.mul hv)
    (fun x hx => mul_nonneg ht.le (hun x hx))
    (fun x hx => mul_nonneg hb.le (hvn x hx)) hTU hTV
    (by
      obtain ⟨x,hx,hux⟩ := hne
      exact ⟨x,hx,add_pos_of_pos_of_nonneg (mul_pos ht hux)
        (mul_nonneg hb.le (hvn x hx))⟩)
  intro x hx
  exact ⟨(mul_pos_iff_of_pos_left ht).mp (hpos x hx).1,
    (mul_pos_iff_of_pos_left hb).mp (hpos x hx).2⟩

/-- A continuous nonnegative weak normalized Euler pair supplies the genuine
classical positive pair with the very same functions. No boundary regularity,
pointwise PDE or strict positivity of the pair is assumed. -/
theorem weak_euler_pair_to_classical (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C4GraphBoundaryAt D.region x)
    (hconn : IsPreconnected D.region) {p q S : ℝ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hS : 0 < S)
    {u v : Plane → ℝ}
    (huc : ContinuousOn u (closure D.region))
    (hvc : ContinuousOn v (closure D.region))
    (hun : ∀ x ∈ D.region, 0 ≤ u x) (hvn : ∀ x ∈ D.region, 0 ≤ v x)
    (hPu : IsH01Poisson D.region (fun x => (v x)^p) u)
    (hPv : IsH01Poisson D.region (fun x => S^((p+1)/p)*(u x)^q) v)
    (hnorm : (∫ x in D.region, (u x)^(q+1)) = 1) :
    ContDiffOn ℝ 1 u (closure D.region) ∧
      ContDiffOn ℝ 1 v (closure D.region) ∧
      ∃ A : EulerDirichletPair D p q S, A.u0 = u ∧ A.v0 = v := by
  have hfu := nonnegative_continuous_power_memLp D hvc hvn (by linarith : 0 ≤ p)
  have hfv := (nonnegative_continuous_power_memLp D huc hun
    (by linarith : 0 ≤ q)).const_mul (S^((p+1)/p))
  obtain ⟨hu1,huz⟩ := continuous_weak_dirichlet_C1 D hg huc hfu hPu
  obtain ⟨hv1,hvz⟩ := continuous_weak_dirichlet_C1 D hg hvc hfv hPv
  have hpu1 : ContDiffOn ℝ 1 (fun x => (v x)^p) D.region := by
    apply ((max_rpow_contDiff_one (by linarith : 1 < p)).comp_contDiffOn
      (hv1.mono subset_closure)).congr
    intro x hx
    simp only [Function.comp_def, max_eq_left (hvn x hx)]
  have hpv1 : ContDiffOn ℝ 1 (fun x => S^((p+1)/p)*(u x)^q) D.region := by
    apply contDiffOn_const.mul
    apply ((max_rpow_contDiff_one (by linarith : 1 < q)).comp_contDiffOn
      (hu1.mono subset_closure)).congr
    intro x hx
    simp only [Function.comp_def, max_eq_left (hun x hx)]
  let hb := D.compact.isBounded.subset subset_closure
  obtain ⟨hu2,hU⟩ := isH01Poisson_C1_interior_classical D.isOpen hb hPu
    (hu1.mono subset_closure) hpu1
  obtain ⟨hv2,hV⟩ := isH01Poisson_C1_interior_classical D.isOpen hb hPv
    (hv1.mono subset_closure) hpv1
  have hpos := normalized_euler_strict_positive D hconn hp hq hS hu2 hv2 hun hvn hU hV hnorm
  refine ⟨hu1,hv1,{
    u0 := u
    v0 := v
    continuous_u0 := huc
    continuous_v0 := hvc
    smooth_u0 := fun x hx => hu2.contDiffAt (D.isOpen.mem_nhds hx)
    smooth_v0 := fun x hx => hv2.contDiffAt (D.isOpen.mem_nhds hx)
    positive_u0 := fun x hx => (hpos x hx).1
    positive_v0 := fun x hx => (hpos x hx).2
    boundary_u0 := huz
    boundary_v0 := hvz
    equation_u0 := hU
    equation_v0 := hV
    normalized := hnorm },rfl,rfl⟩

end PlanarPDE.LeastEnergy
