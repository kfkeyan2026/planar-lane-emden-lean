import NormalizedBoundaryLocalGraph

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

namespace PlanarPDE.AllPathSourceRobin

open RadialPower.ProjectionBoundaryGeometry

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem local_graph_point_mem_frontier {Ω W : Set V}
    (hΩ : IsOpen Ω) (hW : IsOpen W)
    (T : V ≃ₜ V) {χ : ℝ → ℝ}
    (hgraph : ∀ y ∈ W, T y ∈ Ω ↔ χ (y 0) < y 1)
    {c : ℝ} (hc : coordinatesToPlane (c, χ c) ∈ W) :
    T (coordinatesToPlane (c, χ c)) ∈ frontier Ω := by
  have hv :
      ContinuousAt (fun t : ℝ => coordinatesToPlane (c, χ c + t)) 0 := by
    fun_prop
  have hw :
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        coordinatesToPlane (c, χ c + t) ∈ W := by
    exact
      (hv.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (by simpa using hW.mem_nhds hc)
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  have hmem :
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        T (coordinatesToPlane (c, χ c + t)) ∈ Ω := by
    filter_upwards [hw, hpos] with t ht hpositive
    apply (hgraph _ ht).2
    change χ c < χ c + t
    exact lt_add_of_pos_right _ hpositive
  have hlim :
      Tendsto (fun t : ℝ => T (coordinatesToPlane (c, χ c + t)))
        (𝓝[>] (0 : ℝ)) (𝓝 (T (coordinatesToPlane (c, χ c)))) := by
    have ht :=
      (T.continuous.continuousAt.comp hv).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    dsimp only [Function.comp_def] at ht
    simpa only [add_zero] using ht
  have hclosure :
      T (coordinatesToPlane (c, χ c)) ∈ closure Ω :=
    mem_closure_of_tendsto hlim hmem
  have hout : T (coordinatesToPlane (c, χ c)) ∉ Ω := by
    intro hin
    have hlt := (hgraph _ hc).1 hin
    change χ c < χ c at hlt
    exact (lt_irrefl (χ c)) hlt
  rw [hΩ.frontier_eq]
  exact ⟨hclosure, hout⟩

theorem zero_trace_annihilates_graph_tangent {Ω W : Set V}
    (hΩ : IsOpen Ω) (hW : IsOpen W)
    (e : V ≃ₗᵢ[ℝ] V) (a : V) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hgraph : ∀ y ∈ W, Rigid.chart e a y ∈ Ω ↔ χ (y 0) < y 1)
    {c : ℝ} (hc : coordinatesToPlane (c, χ c) ∈ W)
    {u : V → ℝ}
    (hu : DifferentiableWithinAt ℝ u (closure Ω)
      (Rigid.chart e a (coordinatesToPlane (c, χ c))))
    (hzero : EqOn u (fun _ => 0) (frontier Ω)) :
    fderivWithin ℝ u (closure Ω)
      (Rigid.chart e a (coordinatesToPlane (c, χ c)))
      (e (coordinatesToPlane (1, deriv χ c))) = 0 := by
  let q : ℝ → V := fun t => coordinatesToPlane (t, χ t)
  let g : ℝ → V := fun t => Rigid.chart e a (q t)
  have hdχ : HasDerivAt χ (deriv χ c) c :=
    (hχ.differentiable one_ne_zero c).hasDerivAt
  have hp :
      HasDerivAt (fun t : ℝ => (t, χ t)) (1, deriv χ c) c :=
    (hasDerivAt_id c).prodMk hdχ
  have hq : HasDerivAt q (coordinatesToPlane (1, deriv χ c)) c := by
    exact
      coordinatesToPlane.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt c hp
  have hg : HasDerivAt g (e (coordinatesToPlane (1, deriv χ c))) c := by
    exact (Rigid.chart_hasFDerivAt e a (q c)).comp_hasDerivAt c hq
  have hw : ∀ᶠ t in 𝓝 c, q t ∈ W :=
    hq.continuousAt.tendsto.eventually (hW.mem_nhds hc)
  have hfront : ∀ᶠ t in 𝓝 c, g t ∈ frontier Ω := by
    filter_upwards [hw] with t ht
    exact local_graph_point_mem_frontier hΩ hW (Rigid.chart e a) hgraph ht
  have hclosure : ∀ᶠ t in 𝓝 c, g t ∈ closure Ω := by
    filter_upwards [hfront] with t ht
    exact frontier_subset_closure ht
  have hcomp :
      HasDerivAt (u ∘ g)
        (fderivWithin ℝ u (closure Ω)
          (Rigid.chart e a (coordinatesToPlane (c, χ c)))
          (e (coordinatesToPlane (1, deriv χ c)))) c :=
    hu.hasFDerivWithinAt.comp_hasDerivAt c hg hclosure
  have heq : (u ∘ g) =ᶠ[𝓝 c] (fun _ => (0 : ℝ)) := by
    filter_upwards [hfront] with t ht
    exact hzero ht
  have hz : HasDerivAt (u ∘ g) 0 c :=
    (hasDerivAt_const c (0 : ℝ)).congr_of_eventuallyEq heq
  exact hcomp.unique hz

end PlanarPDE.AllPathSourceRobin
