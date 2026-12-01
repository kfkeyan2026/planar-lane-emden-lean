import LinearLocalClassicalDecomposition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine local classical equation implies the test identity. The
cutoff construction supplies all required global extensions and integrability. -/
theorem local_classical_distribution {R:ℝ} (hR:0<R) {u f:E→ℝ}
    (hu:ContDiffOn ℝ 2 u (ball 0 (2*R)))
    (he:∀x∈ball (0:E) R,-Laplacian.laplacian u x=f x)
    {φ:E→ℝ} (hφ:DeGiorgi.IsSmoothTestOn (ball (0:E) R) φ) :
    (∫x in ball (0:E) R,u x*Laplacian.laplacian φ x)=
      -(∫x in ball (0:E) R,f x*φ x) := by
  let b:ContDiffBump (0:E) :=
    {rIn:=R,rOut:=3*R/2,rIn_pos:=hR,rIn_lt_rOut:=by linarith}
  let U:E→ℝ := fun x=>b x*u x
  have hU:ContDiff ℝ 2 U := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈tsupport b
    · have hr:dist x 0≤3*R/2 := by
        have hxb:x∈closedBall (0:E) b.rOut := by simpa [b.tsupport_eq] using hx
        exact mem_closedBall.mp hxb
      have hxB:x∈ball (0:E) (2*R) := mem_ball.mpr (by linarith)
      exact b.contDiffAt.mul ((hu x hxB).contDiffAt (isOpen_ball.mem_nhds hxB))
    · have hz:b=ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      apply (contDiffAt_const:ContDiffAt ℝ 2 (fun _:E=>(0:ℝ)) x).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      change b y=0 at hy
      simp only [U,hy,zero_mul]
  have hUe (x:E) (hx:x∈ball (0:E) R):U=ᶠ[𝓝 x] u := by
    have hh:=b.eventuallyEq_one_of_mem_ball hx
    filter_upwards [hh] with y hy
    change b y=1 at hy
    simp only [U,hy,one_mul]
  let wU:DeGiorgi.MemW1pWitness 2 U (ball (0:E) R) :=
    contDiffWitness isOpen_ball isBounded_ball (hU.of_le (by norm_num))
  have h1:=weak_witness_laplacian_distribution isOpen_ball isBounded_ball wU hφ
  have h2:=witness_laplacian_test isOpen_ball isBounded_ball hU wU hφ
  have hi:(∫x in ball (0:E) R,(-Laplacian.laplacian U x)*φ x)=
      ∫x in ball (0:E) R,f x*φ x := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [(laplacian_congr_nhds (hUe x hx)).eq_of_nhds,he x hx]
  have hj:(∫x in ball (0:E) R,U x*Laplacian.laplacian φ x)=
      ∫x in ball (0:E) R,u x*Laplacian.laplacian φ x := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [(hUe x hx).eq_of_nhds]
  rw [hi] at h2
  rw [hj] at h1
  linarith

end RadialPower.ProjectedLinear
