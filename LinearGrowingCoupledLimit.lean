import LinearGrowingPairCompactness
import LinearPoissonClassicalLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine common global bound passes to the actual locally uniform pair
limit. Only eventual bounds on each ball are used. -/
theorem local_uniform_pair_bound {u v:ℕ→E→ℝ} {U V:E→ℝ} {M:ℝ}
    (hlu:∀R:ℝ,TendstoUniformlyOn u U atTop (closedBall 0 R))
    (hlv:∀R:ℝ,TendstoUniformlyOn v V atTop (closedBall 0 R))
    (hb:∀R:ℝ,0<R→∀ᶠn in atTop,∀x∈closedBall (0:E) R,|u n x|+|v n x|≤M) :
    ∀x,|U x|+|V x|≤M := by
  intro x
  have hR:0<‖x‖+1 := by positivity
  have hx:x∈closedBall (0:E) (‖x‖+1) := by
    simp only [mem_closedBall,dist_zero_right]
    linarith
  have hl:=((hlu _).tendsto_at hx).abs.add (((hlv _).tendsto_at hx).abs)
  exact le_of_tendsto hl ((hb _ hR).mono (fun _ hn=>hn x hx))

/-- Actual locally bounded coupled Poisson sequences have one common
subsequence with global C2 limits solving the genuine limiting equations.
The derivative convergence is for the actual derivatives of those same limits. -/
theorem growing_coupled_classical_subsequence {α:ℝ} (hα:0<α) (hα1:α<1)
    (u v a b s t:ℕ→E→ℝ) {A B S T:E→ℝ}
    (hA:ContDiff ℝ 1 A) (hB:ContDiff ℝ 1 B)
    (hS:ContDiff ℝ 1 S) (hT:ContDiff ℝ 1 T)
    (hla:∀R:ℝ,TendstoUniformlyOn a A atTop (closedBall 0 R))
    (hlb:∀R:ℝ,TendstoUniformlyOn b B atTop (closedBall 0 R))
    (hls:∀R:ℝ,TendstoUniformlyOn s S atTop (closedBall 0 R))
    (hlt:∀R:ℝ,TendstoUniformlyOn t T atTop (closedBall 0 R))
    (hU:∀R:ℝ,0<R→∃M:ℝ,0≤M ∧ ∀ᶠn in atTop,
      ContDiffOn ℝ 2 (u n) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (fun x=>a n x*v n x+s n x) (volume.restrict (ball 0 R)) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (u n) x=a n x*v n x+s n x) ∧
      (∀ᵐx ∂volume.restrict (ball 0 R),|a n x*v n x+s n x|≤M) ∧
      (∀x∈ball (0:E) R,|u n x|≤M))
    (hV:∀R:ℝ,0<R→∃M:ℝ,0≤M ∧ ∀ᶠn in atTop,
      ContDiffOn ℝ 2 (v n) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (fun x=>b n x*u n x+t n x) (volume.restrict (ball 0 R)) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (v n) x=b n x*u n x+t n x) ∧
      (∀ᵐx ∂volume.restrict (ball 0 R),|b n x*u n x+t n x|≤M) ∧
      (∀x∈ball (0:E) R,|v n x|≤M)) :
    ∃ U V:E→ℝ,∃φ:ℕ→ℕ,StrictMono φ ∧ ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      (∀x,-Laplacian.laplacian U x=A x*V x+S x) ∧
      (∀x,-Laplacian.laplacian V x=B x*U x+T x) ∧
      ∀R:ℝ,TendstoUniformlyOn (fun n=>u (φ n)) U atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>v (φ n)) V atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (u (φ n))) (fderiv ℝ U) atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (v (φ n))) (fderiv ℝ V) atTop (closedBall 0 R) := by
  obtain ⟨U,V,φ,hφ,hUC,hVC,hl⟩ := growing_poisson_pair_C1_subsequence hα hα1
    u v (fun n x=>a n x*v n x+s n x) (fun n x=>b n x*u n x+t n x) hU hV
  have hr:∀R:ℝ,0<R→∀ᶠn in atTop,
      ContDiffOn ℝ 2 (u (φ n)) (ball 0 (2*R)) ∧
      ContDiffOn ℝ 2 (v (φ n)) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (fun x=>a (φ n) x*v (φ n) x+s (φ n) x) (volume.restrict (ball 0 R)) ∧
      AEStronglyMeasurable (fun x=>b (φ n) x*u (φ n) x+t (φ n) x) (volume.restrict (ball 0 R)) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (u (φ n)) x=a (φ n) x*v (φ n) x+s (φ n) x) ∧
      (∀x∈ball (0:E) R,-Laplacian.laplacian (v (φ n)) x=b (φ n) x*u (φ n) x+t (φ n) x) := by
    intro R hR
    obtain ⟨M,_hM,hu⟩:=hU R hR
    obtain ⟨N,_hN,hv⟩:=hV R hR
    filter_upwards [hφ.tendsto_atTop.eventually hu,hφ.tendsto_atTop.eventually hv] with n hn hm
    exact ⟨hn.1,hm.1,hn.2.1,hm.2.1,hn.2.2.1,hm.2.2.1⟩
  have hc:=coupled_local_uniform_limit_classical
    (fun n=>u (φ n)) (fun n=>v (φ n)) (fun n=>a (φ n)) (fun n=>b (φ n))
    (fun n=>s (φ n)) (fun n=>t (φ n)) hUC hVC hA hB hS hT
    (fun R=>(hl R).1) (fun R=>(hl R).2.1)
    (fun R=>(hla R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop)
    (fun R=>(hlb R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop)
    (fun R=>(hls R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop)
    (fun R=>(hlt R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop) hr
  exact ⟨U,V,φ,hφ,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2,hl⟩

end RadialPower.ProjectedLinear
