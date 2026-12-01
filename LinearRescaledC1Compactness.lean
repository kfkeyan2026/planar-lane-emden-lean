import LinearLocalC1Subsequence
import LinearLocalRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A common subsequence for the actual two rescaled solutions. The only
uniform analytic bounds are the values and the genuinely rescaled RHS. -/
theorem rescaled_poisson_pair_C1_subsequence {R a M:ℝ}
    (hR:0<R) (ha:0<a) (ha1:a<1) (hM:0≤M)
    (Ω:ℕ→Set E) (u v f g:ℕ→E→ℝ) (ξ:ℕ→E) (δ:ℕ→ℝ)
    (hd:∀n,0<δ n)
    (hu:∀n,ContDiffOn ℝ 2 (u n) (Ω n))
    (hv:∀n,ContDiffOn ℝ 2 (v n) (Ω n))
    (hf:∀n,ContinuousOn (f n) (Ω n)) (hg:∀n,ContinuousOn (g n) (Ω n))
    (heu:∀n,∀x∈Ω n,-Laplacian.laplacian (u n) x=f n x)
    (hev:∀n,∀x∈Ω n,-Laplacian.laplacian (v n) x=g n x)
    (hmap:∀n,MapsTo (fun y:E=>ξ n+δ n•y) (ball 0 (2*R)) (Ω n))
    (hb:∀n,∀y∈ball (0:E) R,|u n (ξ n+δ n•y)|+|v n (ξ n+δ n•y)|≤M)
    (hfb:∀n,∀y∈ball (0:E) R,
      (δ n)^2*(|f n (ξ n+δ n•y)|+|g n (ξ n+δ n•y)|)≤M) :
    ∃ U V:E→ℝ, ∃ φ:ℕ→ℕ,StrictMono φ ∧
      ContDiffOn ℝ 1 U (ball 0 (R/4)) ∧ ContDiffOn ℝ 1 V (ball 0 (R/4)) ∧
      TendstoUniformlyOn (fun n y=>u (φ n) (ξ (φ n)+δ (φ n)•y)) U atTop (closedBall 0 (R/8)) ∧
      TendstoUniformlyOn (fun n y=>v (φ n) (ξ (φ n)+δ (φ n)•y)) V atTop (closedBall 0 (R/8)) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>u (φ n) (ξ (φ n)+δ (φ n)•y)))
        (fderiv ℝ U) atTop (closedBall 0 (R/8)) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>v (φ n) (ξ (φ n)+δ (φ n)•y)))
        (fderiv ℝ V) atTop (closedBall 0 (R/8)) := by
  let u' n y := u n (ξ n+δ n•y)
  let v' n y := v n (ξ n+δ n•y)
  let f' n y := (δ n)^2*f n (ξ n+δ n•y)
  let g' n y := (δ n)^2*g n (ξ n+δ n•y)
  have hsmall:ball (0:E) R⊆ball (0:E) (2*R) := ball_subset_ball (by linarith)
  have hcu n := rescaled_classical_poisson (hu n) (heu n) (ξ n) (hd n) (hmap n)
  have hcv n := rescaled_classical_poisson (hv n) (hev n) (ξ n) (hd n) (hmap n)
  have hcf n : AEStronglyMeasurable (f' n) (volume.restrict (ball 0 R)) := by
    apply ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball
    exact continuousOn_const.mul ((hf n).comp (by fun_prop) ((hmap n).mono_left hsmall))
  have hcg n : AEStronglyMeasurable (g' n) (volume.restrict (ball 0 R)) := by
    apply ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball
    exact continuousOn_const.mul ((hg n).comp (by fun_prop) ((hmap n).mono_left hsmall))
  have hff n : ∀ᵐy ∂volume.restrict (ball 0 R),|f' n y|≤M := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    dsimp [f']
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      (sq_nonneg _)).trans (hfb n y hy)
  have hgg n : ∀ᵐy ∂volume.restrict (ball 0 R),|g' n y|≤M := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    dsimp [g']
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
      (sq_nonneg _)).trans (hfb n y hy)
  have hub n : ∀y∈ball (0:E) R,|u' n y|≤M :=
    fun y hy=>(le_add_of_nonneg_right (abs_nonneg _)).trans (hb n y hy)
  have hvb n : ∀y∈ball (0:E) R,|v' n y|≤M :=
    fun y hy=>(le_add_of_nonneg_left (abs_nonneg _)).trans (hb n y hy)
  obtain ⟨U,φ,hφ,hU,hul,hud⟩ := local_poisson_C1_subsequence hR ha ha1 hM u' f'
    (fun n=>(hcu n).1) hcf (fun n y hy=>(hcu n).2 y (hsmall hy)) hff hub
  obtain ⟨V,ψ,hψ,hV,hvl,hvd⟩ := local_poisson_C1_subsequence hR ha ha1 hM
    (fun n=>v' (φ n)) (fun n=>g' (φ n))
    (fun n=>(hcv (φ n)).1) (fun n=>hcg (φ n))
    (fun n y hy=>(hcv (φ n)).2 y (hsmall hy)) (fun n=>hgg (φ n)) (fun n=>hvb (φ n))
  exact ⟨U,V,φ∘ψ,hφ.comp hψ,hU,hV,
    hul.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop,hvl,
    hud.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop,hvd⟩

end RadialPower.ProjectedLinear
