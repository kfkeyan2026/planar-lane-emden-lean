import Mathlib

set_option linter.deprecated false
namespace PlanarArxiv.CompactCompression

open Filter Set
open scoped Topology

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {l : Filter ι}

omit [CompleteSpace E] in
/-- Strong convergence of contractions is uniform on the image of the unit ball
under a compact operator. -/
theorem tendsto_compact_comp_left
    (P : ι → E →L[𝕜] E) (K : E →L[𝕜] E)
    (hK : IsCompactOperator K)
    (hP : ∀ i, ‖P i‖ ≤ 1)
    (hstrong : ∀ x : E, Tendsto (fun i => P i x) l (𝓝 x)) :
    Tendsto (fun i => (P i).comp K) l (𝓝 K) := by
  obtain ⟨s, hs, hsub⟩ :
      ∃ s : Set E, IsCompact s ∧ K '' Metric.closedBall (0 : E) 1 ⊆ s := by
    obtain ⟨s, hs₁, hs₂⟩ := hK.image_closedBall_subset_compact 1
    exact ⟨s, by assumption, by assumption⟩
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨t, ht, hcover⟩ :=
    Metric.totallyBounded_iff.mp hs.totallyBounded (ε / 4) hδ
  have hpoint (y : E) : ∀ᶠ i in l, ‖P i y - y‖ < ε / 4 := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.1 (hstrong y) (ε / 4) hδ)
  have hfinite (u : Set E) (hu : u.Finite) :
      ∀ᶠ i in l, ∀ y ∈ u, ‖P i y - y‖ < ε / 4 := by
    exact hu.eventually_all.mpr (fun y _ => hpoint y)
  filter_upwards [hfinite t ht] with i hi
  rw [dist_eq_norm]
  have hop : ‖(P i).comp K - K‖ ≤ 3 * (ε / 4) := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    have hxball : x ∈ Metric.closedBall (0 : E) 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right, hx] using
        (le_rfl : (1 : ℝ) ≤ 1)
    have hKx : K x ∈ s := hsub ⟨x, hxball, rfl⟩
    have hmem := hcover hKx
    simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
    obtain ⟨y, hyt, hy⟩ := hmem
    have hxy : ‖K x - y‖ < ε / 4 := by
      simpa only [dist_eq_norm] using hy
    have hyx : ‖y - K x‖ < ε / 4 := by
      simpa only [norm_sub_rev] using hxy
    have hLip : ‖P i (K x - y)‖ ≤ ‖K x - y‖ := by
      calc
        ‖P i (K x - y)‖ ≤ ‖P i‖ * ‖K x - y‖ :=
          (P i).le_opNorm _
        _ ≤ 1 * ‖K x - y‖ :=
          mul_le_mul_of_nonneg_right (hP i) (norm_nonneg _)
        _ = ‖K x - y‖ := one_mul _
    have hsplit :
        P i (K x) - K x =
          (P i (K x - y) + (P i y - y)) + (y - K x) := by
      rw [map_sub]
      abel
    change ‖P i (K x) - K x‖ ≤ 3 * (ε / 4)
    rw [hsplit]
    calc
      _ ≤ ‖P i (K x - y) + (P i y - y)‖ + ‖y - K x‖ :=
        norm_add_le _ _
      _ ≤ (‖P i (K x - y)‖ + ‖P i y - y‖) + ‖y - K x‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ ≤ 3 * (ε / 4) := by
        linarith [hi y hyt]
  exact hop.trans_lt (by linarith)

/-- Self-adjoint contractions converging strongly to the identity give
operator-norm convergence of the two-sided compressions of a compact
self-adjoint operator. Self-adjointness is stated as equality with the adjoint. -/
theorem tendsto_compact_compression
    (P : ι → E →L[𝕜] E) (K : E →L[𝕜] E)
    (hK : IsCompactOperator K)
    (hKsa : K.adjoint = K)
    (hP : ∀ i, ‖P i‖ ≤ 1)
    (hPsa : ∀ i, (P i).adjoint = P i)
    (hstrong : ∀ x : E, Tendsto (fun i => P i x) l (𝓝 x)) :
    Tendsto (fun i => ((P i).comp K).comp (P i)) l (𝓝 K) := by
  have hleft := tendsto_compact_comp_left P K hK hP hstrong
  have hadjoint : Continuous (fun T : E →L[𝕜] E => T.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have hright : Tendsto (fun i => K.comp (P i)) l (𝓝 K) := by
    have h := (hadjoint.continuousAt (x := K)).tendsto.comp hleft
    change Tendsto (fun i => ((P i).comp K).adjoint) l (𝓝 K.adjoint) at h
    simpa only [ContinuousLinearMap.adjoint_comp, hKsa, hPsa] using h
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.1 hleft (ε / 2) hhalf,
    Metric.tendsto_nhds.1 hright (ε / 2) hhalf] with i hi_left hi_right
  simp only [dist_eq_norm] at hi_left hi_right ⊢
  have hsplit :
      ((P i).comp K).comp (P i) - K =
        ((P i).comp K - K).comp (P i) + (K.comp (P i) - K) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, sub_apply, add_apply]
    abel
  have hcomp :
      ‖((P i).comp K - K).comp (P i)‖ ≤ ‖(P i).comp K - K‖ := by
    calc
      _ ≤ ‖(P i).comp K - K‖ * ‖P i‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(P i).comp K - K‖ * 1 :=
        mul_le_mul_of_nonneg_left (hP i) (norm_nonneg _)
      _ = ‖(P i).comp K - K‖ := mul_one _
  rw [hsplit]
  calc
    _ ≤ ‖((P i).comp K - K).comp (P i)‖ + ‖K.comp (P i) - K‖ :=
      norm_add_le _ _
    _ ≤ ‖(P i).comp K - K‖ + ‖K.comp (P i) - K‖ :=
      add_le_add hcomp le_rfl
    _ < ε := by linarith

end PlanarArxiv.CompactCompression
