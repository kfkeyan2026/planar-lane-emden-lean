import NormalizedBoundaryGraphGeometry
import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace PlanarArxiv.BoundaryGeometry

open PlanarPDE.NormalizedBoundary RadialPower.ProjectionBoundaryGeometry

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The lift by the negative graph function gives a differentiable right inverse. -/
private theorem graphLiftDerivative_surjective
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (z : Plane) :
    Function.Surjective (euclideanLiftDerivative (deriv χ (z 0))) := by
  let g : Plane → Plane := euclideanGraphLift χ
  let k : Plane → Plane := euclideanGraphLift (fun t => -χ t)
  have hk : Function.RightInverse k g := by
    intro y
    have hp :
        (y 0, (y 1 + -χ (y 0)) + χ (y 0)) =
          coordinatesToPlane.symm y := by
      change (y 0, (y 1 + -χ (y 0)) + χ (y 0)) = (y 0, y 1)
      simp [add_assoc]
    calc
      g (k y) = coordinatesToPlane (y 0, (y 1 + -χ (y 0)) + χ (y 0)) := rfl
      _ = y := by rw [hp, coordinatesToPlane.apply_symm_apply]
  have hkz : k (g z) = z := by
    change coordinatesToPlane (z 0,(z 1+χ (z 0))+-χ (z 0))=z
    rw [add_neg_cancel_right]
    exact coordinatesToPlane.apply_symm_apply z
  have hg' : HasFDerivAt g (euclideanLiftDerivative (deriv χ (z 0))) z :=
    euclideanGraphLift_hasFDerivAt (hχ.differentiable one_ne_zero).differentiableAt
  have hk' :
      HasFDerivAt k
        (euclideanLiftDerivative (deriv (fun t => -χ t) (g z 0))) (g z) :=
    euclideanGraphLift_hasFDerivAt
      ((hχ.neg).differentiable one_ne_zero).differentiableAt
  have hgk : g ∘ k = (id : Plane → Plane) := funext hk
  rw [← hkz] at hg'
  have hcomp := hg'.comp (g z) hk'
  rw [hgk] at hcomp
  have hd := hcomp.unique (hasFDerivAt_id (g z))
  intro v
  refine ⟨euclideanLiftDerivative (deriv (fun t => -χ t) (g z 0)) v, ?_⟩
  exact congrArg (fun L : Plane →L[ℝ] Plane => L v) hd

/-- Geometric unique differentiability on the closure of an open set with the
original C² boundary charts. This is a prerequisite for within-derivative
boundary estimates in the construction toward Corollary 5.24. -/
theorem finite_C2_uniqueDiffOn_closure {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hboundary : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x) :
    UniqueDiffOn ℝ (closure Ω) := by
  intro x hx
  by_cases hxin : x ∈ Ω
  · exact uniqueDiffWithinAt_of_mem_nhds
      (Filter.mem_of_superset (hΩ.mem_nhds hxin) subset_closure)
  have hfront : x ∈ frontier Ω := by
    change x ∈ closure Ω \ interior Ω
    exact ⟨hx, fun hi => hxin (interior_subset hi)⟩
  obtain ⟨e, a, ψ, I, W, c, hW, hI, hψ, hc, hzW, hzx, hside⟩ :=
    hboundary x hfront
  obtain ⟨r, hr, _, χ, hχ, hagree, _⟩ :=
    finite_C1_graph_local_extension hI
      (show ContDiffOn ℝ 1 ψ I from hψ.of_le (by norm_num)) hc
  let z : Plane := coordinatesToPlane (c, 0)
  let g : Plane → Plane := euclideanGraphLift χ
  let T : Plane ≃ₜ Plane := Rigid.chart e a
  let p₀ : Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp coordinatesToPlane.symm.toContinuousLinearMap
  let p₁ : Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp coordinatesToPlane.symm.toContinuousLinearMap
  let H : Set Plane := {u | 0 ≤ p₁ u}
  let N : Set Plane := g ⁻¹' W ∩ p₀ ⁻¹' Metric.ball c r
  have hg : Continuous g := (euclideanGraphLift_contDiff hχ).continuous
  have hN : IsOpen N :=
    (hW.preimage hg).inter (Metric.isOpen_ball.preimage p₀.continuous)
  have hgz : g z = euclideanGraphLift ψ z := by
    have hχc : χ c = ψ c :=
      hagree (Metric.mem_ball_self hr)
    change coordinatesToPlane (c, 0 + χ c) = coordinatesToPlane (c, 0 + ψ c)
    rw [hχc]
  have hzN : z ∈ N :=
    ⟨by change g z ∈ W; rw [hgz]; exact hzW, Metric.mem_ball_self hr⟩
  have hzH : z ∈ H := by change (0:ℝ) ≤ 0; exact le_rfl
  have hconv : Convex ℝ H := by
    intro u hu v hv α β hα hβ _
    change 0 ≤ p₁ u at hu
    change 0 ≤ p₁ v at hv
    change 0 ≤ p₁ (α • u + β • v)
    rw [map_add, map_smul, map_smul]
    exact add_nonneg (mul_nonneg hα hu) (mul_nonneg hβ hv)
  have hint : (interior H).Nonempty := by
    let U : Set Plane := p₁ ⁻¹' Set.Ioi 0
    have hU : IsOpen U := isOpen_Ioi.preimage p₁.continuous
    have hUH : U ⊆ H := by
      intro u hu
      change 0 ≤ p₁ u
      exact (show 0 < p₁ u from hu).le
    exact ⟨coordinatesToPlane (c, 1), interior_maximal hUH hU
      (show (0 : ℝ) < 1 by norm_num)⟩
  have hlocal : UniqueDiffWithinAt ℝ (H ∩ N) z :=
    (uniqueDiffWithinAt_convex hconv hint (subset_closure hzH)).inter (hN.mem_nhds hzN)
  have hgd : HasFDerivAt g (euclideanLiftDerivative (deriv χ (z 0))) z :=
    euclideanGraphLift_hasFDerivAt (hχ.differentiable one_ne_zero).differentiableAt
  have himage : UniqueDiffWithinAt ℝ (g '' (H ∩ N)) (g z) :=
    hgd.hasFDerivWithinAt.uniqueDiffWithinAt hlocal
      (graphLiftDerivative_surjective hχ z).denseRange
  have hTsurj :
      Function.Surjective (e.toContinuousLinearEquiv.toContinuousLinearMap) :=
    e.surjective
  have hrigid : UniqueDiffWithinAt ℝ (T '' (g '' (H ∩ N))) (T (g z)) :=
    (Rigid.chart_hasFDerivAt e a (g z)).hasFDerivWithinAt.uniqueDiffWithinAt
      himage hTsurj.denseRange
  have hsub : T '' (g '' (H ∩ N)) ⊆ closure Ω := by
    rintro _ ⟨_, ⟨u, ⟨huH, huN⟩, rfl⟩, rfl⟩
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let γ : ℝ → Plane := fun t => coordinatesToPlane (u 0, u 1 + t)
    have hγ : Continuous γ :=
      coordinatesToPlane.continuous.comp
        (continuous_const.prodMk (continuous_const.add continuous_id))
    have hγ₀ : γ 0 = u := by
      change coordinatesToPlane (u 0, u 1 + 0) = u
      rw [add_zero]
      exact coordinatesToPlane.apply_symm_apply u
    let B : Set Plane := Metric.ball (T (g u)) ε
    let A : Set ℝ := γ ⁻¹' (N ∩ (T ∘ g) ⁻¹' B)
    have hA : IsOpen A :=
      (hN.inter (Metric.isOpen_ball.preimage (T.continuous.comp hg))).preimage hγ
    have h₀A : 0 ∈ A := by
      change γ 0 ∈ N ∩ (T ∘ g) ⁻¹' B
      rw [hγ₀]
      change u ∈ N ∧ T (g u) ∈ Metric.ball (T (g u)) ε
      exact ⟨huN, Metric.mem_ball_self (x := T (g u)) hε⟩
    obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.mp (hA.mem_nhds h₀A)
    have ht : (0 : ℝ) < δ / 2 := by linarith
    have htball : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
      linarith
    have htA : δ / 2 ∈ A := hδA htball
    change γ (δ / 2) ∈ N ∩ (T ∘ g) ⁻¹' B at htA
    let v := γ (δ / 2)
    have hvN : v ∈ N := htA.1
    have hvW : g v ∈ W := hvN.1
    have hvball : v 0 ∈ Metric.ball c r := hvN.2
    have hvpos : 0 < v 1 :=
      add_pos_of_nonneg_of_pos (show 0 ≤ u 1 from huH) ht
    have hvc := euclideanGraphLift_components χ v
    have hvΩ : T (g v) ∈ Ω := by
      apply (hside (g v) hvW).mpr
      change ψ (g v 0) < g v 1
      rw [show g v 0 = v 0 from hvc.1, show g v 1 = v 1 + χ (v 0) from hvc.2,
        hagree hvball]
      linarith
    have hvdist : dist (T (g v)) (T (g u)) < ε := htA.2
    exact ⟨T (g v), hvΩ, by simpa only [dist_comm] using hvdist⟩
  have hbase : T (g z) = x := by
    rw [hgz]
    exact hzx
  rw [← hbase]
  exact hrigid.mono hsub

end PlanarArxiv.BoundaryGeometry
