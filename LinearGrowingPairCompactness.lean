import LinearGrowingPoissonCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Both genuine expanding-domain solutions converge along the same
subsequence, with their actual derivatives, on every fixed closed ball. -/
theorem growing_poisson_pair_C1_subsequence {a:ℝ} (ha:0<a) (ha1:a<1)
    (u v f g:ℕ→E→ℝ)
    (hU:∀R:ℝ,0<R→∃M:ℝ,0≤M ∧ ∀ᶠn in atTop,
      ContDiffOn ℝ 2 (u n) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (f n) (volume.restrict (ball 0 R)) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (u n) x=f n x) ∧
      (∀ᵐx ∂volume.restrict (ball 0 R),|f n x|≤M) ∧
      (∀x∈ball (0:E) R,|u n x|≤M))
    (hV:∀R:ℝ,0<R→∃M:ℝ,0≤M ∧ ∀ᶠn in atTop,
      ContDiffOn ℝ 2 (v n) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (g n) (volume.restrict (ball 0 R)) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (v n) x=g n x) ∧
      (∀ᵐx ∂volume.restrict (ball 0 R),|g n x|≤M) ∧
      (∀x∈ball (0:E) R,|v n x|≤M)) :
    ∃ U V:E→ℝ,∃φ:ℕ→ℕ,StrictMono φ ∧ ContDiff ℝ 1 U ∧ ContDiff ℝ 1 V ∧
      ∀R:ℝ,TendstoUniformlyOn (fun n=>u (φ n)) U atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>v (φ n)) V atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (u (φ n))) (fderiv ℝ U) atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (v (φ n))) (fderiv ℝ V) atTop (closedBall 0 R) := by
  obtain ⟨U,φ,hφ,hUC,hUL⟩ := growing_poisson_C1_subsequence ha ha1 u f hU
  have hV' R hR := hV R hR
  have hsub : ∀R:ℝ,0<R→∃M:ℝ,0≤M ∧ ∀ᶠn in atTop,
      ContDiffOn ℝ 2 (v (φ n)) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (g (φ n)) (volume.restrict (ball 0 R)) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (v (φ n)) x=g (φ n) x) ∧
      (∀ᵐx ∂volume.restrict (ball 0 R),|g (φ n) x|≤M) ∧
      (∀x∈ball (0:E) R,|v (φ n) x|≤M) := by
    intro R hR
    obtain ⟨M,hM,hb⟩ := hV' R hR
    exact ⟨M,hM,hφ.tendsto_atTop.eventually hb⟩
  obtain ⟨V,ψ,hψ,hVC,hVL⟩ := growing_poisson_C1_subsequence ha ha1
    (fun n=>v (φ n)) (fun n=>g (φ n)) hsub
  exact ⟨U,V,φ∘ψ,hφ.comp hψ,hUC,hVC,fun R=>
    ⟨(hUL R).1.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop,(hVL R).1,
      (hUL R).2.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop,(hVL R).2⟩⟩

end RadialPower.ProjectedLinear
