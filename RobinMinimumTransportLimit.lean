import RobinMinimumProbabilityDensity
import RobinMinimumActualTransport

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology
namespace PlanarPDE.RobinMinimum
open NormalizedBoundary AllPathSourceRobin
open RadialPower.MatchingGreen RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

theorem AreaTransport.green_difference_bounds (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {a b : Plane} (T : AreaTransport D.region a b) :
    ∃C : ℝ,0<C ∧ ∀z,‖interiorGreenDifference D.isOpen
      (D.compact.isBounded.subset subset_closure) hg T.map z‖≤C := by
  apply interiorGreenDifference_bounded D.isOpen
    (D.compact.isBounded.subset subset_closure) hg
    T.compact_supportSet T.supportSet_subset T.map T.map.injective T.mapsTo T.fixed_outside
    (K:=max T.bound 1) (le_max_right _ _)
  · intro x y
    exact (T.forward_bound x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · intro x y
    exact (T.reverse_bound x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

theorem actual_transport_probability_integral (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    {a b : Plane} (T : AreaTransport D.region a b)
    {p q : ℝ} (hp : 0<p) (hq : 0<q) (Z : Solution D p q) :
    (∫z:closure D.region × closure D.region,
      interiorGreenDifference D.isOpen (D.compact.isBounded.subset subset_closure) hg T.map
        ((z.1:Plane),(z.2:Plane))
      ∂((domainPowerClosureProbability D Z.u Z.continuous_u Z.positive_u q hq :
        Measure (closure D.region)).prod
        (domainPowerClosureProbability D Z.v Z.continuous_v Z.positive_v p hp :
        Measure (closure D.region)))) =
    (∫x in D.region,∫y in D.region,
      (canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (T.map x,T.map y)-
        canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,y))*
          (Z.v y)^p*(Z.u x)^q)/
      ((∫x in D.region,(Z.v x)^p)*(∫x in D.region,(Z.u x)^q)) := by
  obtain ⟨C,_hC,hbound⟩ := T.green_difference_bounds D hg
  rw [actual_product_probability_integral D Z.continuous_u Z.continuous_v
    Z.positive_u Z.positive_v hp hq _
    (interiorGreenDifference_measurable D.isOpen
      (D.compact.isBounded.subset subset_closure) hg T.map T.map.continuous T.mapsTo) hbound]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with y hy
  simp only [interiorGreenDifference,indicator_of_mem (show (x,y)∈D.region ×ˢ D.region from ⟨hx,hy⟩)]

/-- The literal Green-difference numerator, normalized by the two actual source
masses, converges to the true Robin difference along the prescribed source path. -/
theorem actual_transport_source_difference_limit (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (a : closure D.region) {b : Plane} (ha : (a:Plane)∈D.region) (hb : b∈D.region)
    (T : AreaTransport D.region a b)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (Z : ∀n,Solution D (p n) (q n))
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n) (hp n)) atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n) (hq n)) atTop (𝓝 (diracProba a))) :
    Tendsto (fun n =>
      (∫x in D.region,∫y in D.region,
        (canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (T.map x,T.map y)-
          canonicalGreen D.isOpen (D.compact.isBounded.subset subset_closure) hg (x,y))*
            ((Z n).v y)^(p n)*((Z n).u x)^(q n))/
        ((∫x in D.region,((Z n).v x)^(p n))*(∫x in D.region,((Z n).u x)^(q n))))
      atTop (𝓝 (canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg a-
        canonicalRobin D.isOpen (D.compact.isBounded.subset subset_closure) hg b)) := by
  have hupper : ∀x y,‖T.map x-T.map y‖ ≤ max T.bound 1*‖x-y‖ := fun x y =>
    (T.forward_bound x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hlower : ∀x y,‖x-y‖ ≤ max T.bound 1*‖T.map x-T.map y‖ := fun x y =>
    (T.reverse_bound x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hlocal : ∀ᶠx in 𝓝 (a:Plane),T.map x=x+(b-(a:Plane)) := by
    filter_upwards [Metric.ball_mem_nhds (a:Plane) T.radius_pos] with x hx
    exact T.local_translation x hx
  have ht := actual_green_difference_probability_limit D.isOpen
    (D.compact.isBounded.subset subset_closure) hg
    T.compact_supportSet T.supportSet_subset T.map T.map.continuous T.map.injective
    T.mapsTo T.fixed_outside (le_max_right T.bound 1) hupper hlower a ha hb hlocal
    _ _ hU hV
  apply ht.congr'
  apply Eventually.of_forall
  intro n
  exact actual_transport_probability_integral D hg T (hp n) (hq n) (Z n)

end PlanarPDE.RobinMinimum
