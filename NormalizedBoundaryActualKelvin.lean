import NormalizedBoundaryKelvinContinuation
import Mathlib.Topology.TietzeExtension

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarPDE.NormalizedBoundary

/-- The physical map from centered inverted coordinates. -/
def centeredKelvinMap (c : Plane) (R : ℝ) (y : Plane) : Plane :=
  c + EuclideanGeometry.inversion 0 R y

theorem centeredKelvinMap_contDiffAt (c : Plane) (R : ℝ) {y : Plane} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 (centeredKelvinMap c R) y :=
  contDiffAt_const.add (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy)

theorem centeredKelvinMap_laplacian (c : Plane) (R : ℝ) {y : Plane} (hy : y ≠ 0)
    {u : Plane → ℝ} (hu : ContDiffAt ℝ 2 u (centeredKelvinMap c R y)) :
    Laplacian.laplacian (fun z => u (centeredKelvinMap c R z)) y =
      kelvinWeight 0 R y * Laplacian.laplacian u (centeredKelvinMap c R y) := by
  have hadd : ContDiffAt ℝ 2 (fun z : Plane => c+z) (EuclideanGeometry.inversion 0 R y) :=
    contDiffAt_const.add contDiffAt_id
  have ht : ContDiffAt ℝ 2 (fun z : Plane => u (c+z)) (EuclideanGeometry.inversion 0 R y) :=
    ContDiffAt.comp (f := fun z : Plane => c+z) (g := u) (EuclideanGeometry.inversion 0 R y) hu hadd
  have hi := laplacian_comp_planar_inversion 0 R hy ht
  change Laplacian.laplacian (fun z => u (centeredKelvinMap c R z)) y = _ at hi
  rw [hi]
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_left]
  rfl

/-- A continuous function on a closed set has a genuine global continuous
representative; equality is retained on the entire closed set. -/
theorem continuous_representative_on_closed {F : Set Plane} (hF : IsClosed F)
    {f : Plane → ℝ} (hf : ContinuousOn f F) :
    ∃ g : Plane → ℝ, Continuous g ∧ EqOn g f F := by
  let fc : C(F,ℝ) := ⟨fun x => f x,continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g,hg⟩ := fc.exists_restrict_eq hF
  refine ⟨g,g.continuous,?_⟩
  intro x hx
  exact congrArg (fun h : C(F,ℝ) => h ⟨x,hx⟩) hg

/-- The same original positive classical solution supplies the weighted Kelvin
system. Only the genuine geometric map/closure/frontier correspondences are
inputs; no transformed equation or reflected comparison is assumed. -/
theorem Solution.centered_kelvin_pair {D : Domain} {p q : ℝ} (S : Solution D p q)
    (c : Plane) (R : ℝ) {A : Set Plane} (hA : IsOpen A)
    (hzero : (0 : Plane) ∉ closure A)
    (hmap : MapsTo (centeredKelvinMap c R) A D.region)
    (hclosure : MapsTo (centeredKelvinMap c R) (closure A) (closure D.region))
    (hfrontier : MapsTo (centeredKelvinMap c R) (frontier A) (frontier D.region)) :
    ∃ T : KelvinDirichletPair A R p q,
      (∀ y ∈ closure A, T.u y = S.u (centeredKelvinMap c R y)) ∧
      (∀ y ∈ closure A, T.v y = S.v (centeredKelvinMap c R y)) := by
  have hΦ : ContinuousOn (centeredKelvinMap c R) (closure A) := by
    intro y hy
    exact (centeredKelvinMap_contDiffAt c R (fun hz => hzero (hz ▸ hy))).continuousAt.continuousWithinAt
  have huc : ContinuousOn (fun y => S.u (centeredKelvinMap c R y)) (closure A) :=
    S.continuous_u.comp hΦ hclosure
  have hvc : ContinuousOn (fun y => S.v (centeredKelvinMap c R y)) (closure A) :=
    S.continuous_v.comp hΦ hclosure
  obtain ⟨u,hu,hueq⟩ := continuous_representative_on_closed isClosed_closure huc
  obtain ⟨v,hv,hveq⟩ := continuous_representative_on_closed isClosed_closure hvc
  have hugu (y : Plane) (hy : y ∈ A) :
      u =ᶠ[𝓝 y] (fun z => S.u (centeredKelvinMap c R z)) := by
    filter_upwards [hA.mem_nhds hy] with z hz
    exact hueq (subset_closure hz)
  have hvgu (y : Plane) (hy : y ∈ A) :
      v =ᶠ[𝓝 y] (fun z => S.v (centeredKelvinMap c R z)) := by
    filter_upwards [hA.mem_nhds hy] with z hz
    exact hveq (subset_closure hz)
  have hΦ2 (y : Plane) (hy : y ∈ A) : ContDiffAt ℝ 2 (centeredKelvinMap c R) y :=
    centeredKelvinMap_contDiffAt c R (fun hz => hzero (hz ▸ subset_closure hy))
  let T : KelvinDirichletPair A R p q := {
    u := u
    v := v
    continuous_u := hu
    continuous_v := hv
    smooth_u := fun y hy => ((S.smooth_u _ (hmap hy)).comp y (hΦ2 y hy)).congr_of_eventuallyEq (hugu y hy)
    smooth_v := fun y hy => ((S.smooth_v _ (hmap hy)).comp y (hΦ2 y hy)).congr_of_eventuallyEq (hvgu y hy)
    positive_u := fun y hy => by rw [hueq (subset_closure hy)]; exact S.positive_u _ (hmap hy)
    positive_v := fun y hy => by rw [hveq (subset_closure hy)]; exact S.positive_v _ (hmap hy)
    boundary_u := fun y hy => by rw [hueq hy.1]; exact S.boundary_u _ (hfrontier hy)
    boundary_v := fun y hy => by rw [hveq hy.1]; exact S.boundary_v _ (hfrontier hy)
    equation_u := fun y hy => by
      rw [(laplacian_congr_nhds (hugu y hy)).eq_of_nhds,
        centeredKelvinMap_laplacian c R (fun hz => hzero (hz ▸ subset_closure hy))
          (S.smooth_u _ (hmap hy)),← mul_neg,S.equation_u _ (hmap hy),hveq (subset_closure hy)]
    equation_v := fun y hy => by
      rw [(laplacian_congr_nhds (hvgu y hy)).eq_of_nhds,
        centeredKelvinMap_laplacian c R (fun hz => hzero (hz ▸ subset_closure hy))
          (S.smooth_v _ (hmap hy)),← mul_neg,S.equation_v _ (hmap hy),hueq (subset_closure hy)] }
  exact ⟨T,fun y hy => hueq hy,fun y hy => hveq hy⟩

/-- Fixed geometric travel yields reflected comparison for the literal Kelvin
transforms of the original solution. All PDE and continuation inputs above
are internally supplied from that same solution. -/
theorem Solution.centered_kelvin_full_travel {D : Domain} {p q : ℝ} (S : Solution D p q)
    (hp : 1 < p) (hq : 1 < q) (c : Plane) {R : ℝ} (hR : 0 < R)
    {A : Set Plane} (hA : IsOpen A) (hbA : Bornology.IsBounded A)
    (hzero : (0 : Plane) ∉ closure A)
    (hmap : MapsTo (centeredKelvinMap c R) A D.region)
    (hclosure : MapsTo (centeredKelvinMap c R) (closure A) (closure D.region))
    (hfrontier : MapsTo (centeredKelvinMap c R) (frontier A) (frontier D.region))
    {e : Plane} (he : ‖e‖ = 1) {a b : ℝ} (hab : a ≤ b) (hb : b < 0)
    (hempty : reflectionCap A e a = ∅)
    (hreflect : ∀ s ∈ Icc a b, MapsTo (planeReflection e s) (reflectionCap A e s) A) :
    ∀ s ∈ Icc a b, ∀ x ∈ closure (reflectionCap A e s),
      S.u (centeredKelvinMap c R x) ≤ S.u (centeredKelvinMap c R (planeReflection e s x)) ∧
      S.v (centeredKelvinMap c R x) ≤ S.v (centeredKelvinMap c R (planeReflection e s x)) := by
  obtain ⟨T,hTu,hTv⟩ := Solution.centered_kelvin_pair S c R hA hzero hmap hclosure hfrontier
  have hc := T.reflected_order_full_geometric_travel hA hbA hp hq hR hzero he hab hb hempty hreflect
  intro s hs x hx
  have hxA : x ∈ closure A := (reflectionCap_closure_subset A e s hx).1
  have hrA : planeReflection e s x ∈ closure A :=
    (hreflect s hs).closure (planeReflection_contDiff e s).continuous hx
  simpa only [hTu x hxA,hTv x hxA,hTu _ hrA,hTv _ hrA] using (hc s hs).1 x hx

end PlanarPDE.NormalizedBoundary

