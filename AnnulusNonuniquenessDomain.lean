import AnnulusNonuniquenessInnerGraph
import AnnulusNonuniquenessRotation
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace PlanarPDE.AnnulusNonuniqueness
open RadialPower.ProjectionBoundaryGeometry
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

def annulus (a b : ℝ) : Set Plane := {x | a<‖x‖ ∧ ‖x‖<b}

theorem annulus_open (a b : ℝ) : IsOpen (annulus a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

theorem annulus_closure_bounds (a b : ℝ) :
    closure (annulus a b) ⊆ {x | a≤‖x‖ ∧ ‖x‖≤b} :=
  closure_minimal (fun _ hx=>⟨hx.1.le,hx.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))

theorem annulus_compact_closure (a b : ℝ) : IsCompact (closure (annulus a b)) := by
  apply (isCompact_closedBall (0:Plane) b).of_isClosed_subset isClosed_closure
  intro x hx
  simpa only [mem_closedBall,dist_zero_right] using (annulus_closure_bounds a b hx).2

theorem annulus_nonempty {a b : ℝ} (ha : 0<a) (hab : a<b) : (annulus a b).Nonempty := by
  refine ⟨WithLp.toLp 2 ![(a+b)/2,0],?_⟩
  have hn : ‖(WithLp.toLp 2 ![(a+b)/2,0] : Plane)‖=(a+b)/2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    simp
  change a<‖_‖ ∧ ‖_‖<b
  rw [hn]
  constructor <;> linarith

def annulusDomain (a b : ℝ) (ha : 0<a) (hab : a<b) : Domain where
  region := annulus a b
  isOpen := annulus_open a b
  compact := annulus_compact_closure a b
  nonempty := annulus_nonempty ha hab

theorem annulus_rotation (a b θ : ℝ) (x : Plane) :
    x∈annulus a b ↔ planeRotation θ x∈annulus a b := by
  simp only [annulus,mem_ofPred_eq,(planeRotation θ).norm_map]

theorem annulus_frontier_norm {a b : ℝ} {x : Plane} (hx : x∈frontier (annulus a b)) :
    ‖x‖=a ∨ ‖x‖=b := by
  have hh := annulus_closure_bounds a b hx.1
  have hn : x∉annulus a b := by simpa only [(annulus_open a b).interior_eq] using hx.2
  by_cases h : a<‖x‖
  · exact Or.inr (le_antisymm hh.2 (le_of_not_gt fun hb=>hn ⟨h,hb⟩))
  · exact Or.inl (le_antisymm (le_of_not_gt h) hh.1)

/-- A graph statement transfers across genuine equality on an open neighborhood. -/
theorem graph_boundary_of_local_eq {Ω Ω' : Set Plane} {x : Plane}
    (hg : C4GraphBoundaryAt Ω x) {U : Set Plane} (hU : IsOpen U) (hxU : x∈U)
    (hEq : ∀y∈U,y∈Ω' ↔ y∈Ω) : C4GraphBoundaryAt Ω' x := by
  obtain ⟨e,t,ψ,I,W,c,hW,hI,hψ,hc,hbase,hpoint,hdom⟩ := hg
  refine ⟨e,t,ψ,I,W∩(Rigid.chart e t)⁻¹' U,c,
    hW.inter (hU.preimage (Rigid.chart e t).continuous),hI,hψ,hc,⟨hbase,?_⟩,hpoint,?_⟩
  · change Rigid.chart e t (euclideanGraphLift ψ (coordinatesToPlane (c,0)))∈U
    rw [hpoint]
    exact hxU
  · intro y hy
    exact (hEq _ hy.2).trans (hdom y hy.1)

/-- Both boundary circles of the literal annulus have actual C4 graph charts. -/
theorem annulus_C4_graph {a b : ℝ} (ha : 0<a) (hab : a<b) :
    ∀x∈frontier (annulus a b),C4GraphBoundaryAt (annulus a b) x := by
  intro x hx
  rcases annulus_frontier_norm hx with hx | hx
  · apply graph_boundary_of_local_eq (actual_exterior_disk_C4_graph a ha x hx)
      (isOpen_lt continuous_norm continuous_const : IsOpen {y:Plane | ‖y‖<b})
      (by change ‖x‖<b; rw [hx]; exact hab)
    intro y hy
    change (a<‖y‖ ∧ ‖y‖<b) ↔ a<‖y‖
    exact and_iff_left hy
  · have hball : x∈frontier (ball (0:Plane) b) := by
      rw [frontier_ball _ (show b≠0 by linarith)]
      simpa only [mem_sphere,dist_zero_right] using hx
    apply graph_boundary_of_local_eq (RadialPower.SharpSchauder.actual_disk_C4_graph b (by linarith) x hball)
      (isOpen_lt continuous_const continuous_norm : IsOpen {y:Plane | a<‖y‖})
      (by change a<‖x‖; rw [hx]; exact hab)
    intro y hy
    change (a<‖y‖ ∧ ‖y‖<b) ↔ y∈ball (0:Plane) b
    simp only [mem_ball,dist_zero_right]
    exact ⟨fun h=>h.2,fun h=>⟨hy,h⟩⟩

/-- Connectedness comes from the actual radial parametrization of the sphere
and interval, rather than being added as a domain assumption. -/
theorem annulus_preconnected {a b : ℝ} (ha : 0<a) : IsPreconnected (annulus a b) := by
  have hrank : 1<Module.rank ℝ Plane := by
    rw [←Module.finrank_eq_rank]
    norm_num [Plane]
  have hc := (isPreconnected_sphere hrank (0:Plane) 1).prod
    (isPreconnected_Ioo : IsPreconnected (Ioo a b))
  have hi := hc.image (fun z : Plane×ℝ => z.2 • z.1)
    (continuous_snd.smul continuous_fst).continuousOn
  have he : (fun z : Plane×ℝ => z.2 • z.1) '' ((sphere (0:Plane) 1) ×ˢ Ioo a b)=annulus a b := by
    ext x
    constructor
    · rintro ⟨⟨u,r⟩,⟨hu,hr⟩,rfl⟩
      have hun : ‖u‖=1 := by simpa only [mem_sphere,dist_zero_right] using hu
      change a<‖r • u‖ ∧ ‖r • u‖<b
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (ha.trans hr.1),hun,mul_one]
      exact hr
    · intro hx
      have hxn : 0<‖x‖ := ha.trans hx.1
      refine ⟨(‖x‖⁻¹ • x,‖x‖),⟨?_,hx⟩,?_⟩
      · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxn),inv_mul_cancel₀ hxn.ne']
      · simp only [smul_smul,mul_inv_cancel₀ hxn.ne',one_smul]
  rwa [he] at hi

end PlanarPDE.AnnulusNonuniqueness
