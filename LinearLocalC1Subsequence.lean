import LinearLocalJetCompactness
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "J" => ℝ × (E →L[ℝ] ℝ)

/-- Actual C1 subsequence convergence of bounded local Poisson solutions.
The limiting derivative is identified by genuine uniform derivative convergence. -/
theorem local_poisson_C1_subsequence {R a M:ℝ}
    (hR:0<R) (ha:0<a) (ha1:a<1) (hM:0≤M)
    (u f:ℕ→E→ℝ)
    (hu:∀n,ContDiffOn ℝ 2 (u n) (ball 0 (2*R)))
    (hf:∀n,AEStronglyMeasurable (f n) (volume.restrict (ball 0 R)))
    (he:∀n,∀x∈ball (0:E) R,-Laplacian.laplacian (u n) x=f n x)
    (hfb:∀n,∀ᵐx ∂volume.restrict (ball 0 R),|f n x|≤M)
    (hub:∀n,∀x∈ball (0:E) R,|u n x|≤M) :
    ∃ v:E→ℝ, ∃ φ:ℕ→ℕ, StrictMono φ ∧
      ContDiffOn ℝ 1 v (ball 0 (R/4)) ∧
      TendstoUniformlyOn (fun n=>u (φ n)) v atTop (closedBall 0 (R/8)) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (u (φ n))) (fderiv ℝ v)
        atTop (closedBall 0 (R/8)) := by
  classical
  let S := closedBall (0:E) (R/4)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) (R/4))
  have hsub:S⊆ball (0:E) (2*R) := by
    intro x hx
    have hh:=mem_closedBall.mp hx
    apply mem_ball.mpr
    linarith
  let F (n:ℕ) : S →ᵇ J := BoundedContinuousFunction.mkOfCompact
    ⟨fun x=>(u n x,fderiv ℝ (u n) x),
      (continuousOn_iff_continuous_domRestrict.mp ((hu n).continuousOn.mono hsub)).prodMk
        (continuousOn_iff_continuous_domRestrict.mp
          (((hu n).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hsub))⟩
  have hF (n:ℕ) (x:S) : F n x=(u n x,fderiv ℝ (u n) x) := rfl
  have hc := local_poisson_jet_precompact hR ha ha1 hM (range F) (by
    rintro g ⟨n,rfl⟩
    exact ⟨u n,f n,hu n,hf n,he n,hfb n,hub n,hF n⟩)
  obtain ⟨g,_hg,φ,hφ,hlim⟩ := hc.tendsto_subseq (fun n=>subset_closure (mem_range_self n))
  have hlimU : TendstoUniformly (fun n=>fun x:S=>F (φ n) x) g atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  let v:E→ℝ := fun x=>if hx:x∈S then (g ⟨x,hx⟩).1 else 0
  let D:E→E→L[ℝ]ℝ := fun x=>if hx:x∈S then (g ⟨x,hx⟩).2 else 0
  have hv (x:S):v x=(g x).1 := by dsimp only [v]; rw [dif_pos x.property]
  have hD (x:S):D x=(g x).2 := by dsimp only [D]; rw [dif_pos x.property]
  have hlv : TendstoUniformlyOn (fun n=>u (φ n)) v atTop S := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hh:=uniformContinuous_fst.comp_tendstoUniformly hlimU
    simpa only [Function.comp_def,hF,hv] using hh
  have hlD : TendstoUniformlyOn (fun n=>fderiv ℝ (u (φ n))) D atTop S := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
    have hh:=uniformContinuous_snd.comp_tendstoUniformly hlimU
    simpa only [Function.comp_def,hF,hD] using hh
  have hDC : ContinuousOn D S := by
    rw [continuousOn_iff_continuous_domRestrict]
    rw [show S.domRestrict D = fun x:S=>(g x).2 by funext x; exact hD x]
    exact g.continuous.snd
  have hi : ball (0:E) (R/4)⊆S := ball_subset_closedBall
  have hder : ∀x∈ball (0:E) (R/4),HasFDerivAt v (D x) x := by
    intro x hx
    refine hasFDerivAt_of_tendstoUniformlyOn (f:=fun n=>u (φ n)) (g:=v)
      isOpen_ball (hlD.mono hi) ?_ ?_ hx
    · intro n x hx
      have hxB:=hsub (hi hx)
      exact ((hu (φ n) x hxB).contDiffAt (isOpen_ball.mem_nhds hxB)).differentiableAt
        (by norm_num) |>.hasFDerivAt
    · intro x hx
      exact hlv.tendsto_at (hi hx)
  have hC : ContDiffOn ℝ 1 v (ball 0 (R/4)) := by
    rw [show (1:ℕ∞ω)=0+1 from rfl,
      contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn isOpen_ball.uniqueDiffOn]
    refine ⟨by simp, D,?_,fun x hx=>(hder x hx).hasFDerivWithinAt⟩
    exact contDiffOn_zero.mpr (hDC.mono hi)
  have hinner:closedBall (0:E) (R/8)⊆ball (0:E) (R/4) := by
    intro x hx
    have hh:=mem_closedBall.mp hx
    apply mem_ball.mpr
    linarith
  refine ⟨v,φ,hφ,hC,hlv.mono (hinner.trans hi),?_⟩
  apply (hlD.mono (hinner.trans hi)).congr_right
  intro x hx
  exact (hder x (hinner hx)).fderiv.symm

end RadialPower.ProjectedLinear
