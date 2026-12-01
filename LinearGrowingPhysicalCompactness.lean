import LinearGrowingCoupledLimit
import LinearLocalRescaling

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Shrinking genuine physical scales exhaust every fixed rescaled ball
inside the original domain. This is a conclusion of the interior-ball geometry. -/
theorem shrinking_scale_eventually_maps_ball {Ω:Set E} {ξ:ℕ→E} {δ:ℕ→ℝ}
    {ρ:ℝ} (hρ:0<ρ) (hδ:∀n,0<δ n) (hl:Tendsto δ atTop (𝓝 0))
    (hball:∀n,ball (ξ n) ρ⊆Ω) (R:ℝ) :
    ∀ᶠn in atTop,MapsTo (fun y:E=>ξ n+δ n•y) (closedBall 0 R) Ω := by
  have hb:∀ᶠn in atTop,δ n*R<ρ :=
    (by simpa only [zero_mul] using hl.mul_const R :
      Tendsto (fun n=>δ n*R) atTop (𝓝 0)).eventually (Iio_mem_nhds hρ)
  filter_upwards [hb] with n hn y hy
  apply hball n
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (hδ n)]
  have hy':‖y‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hy
  exact (mul_le_mul_of_nonneg_left hy' (hδ n).le).trans_lt hn

/-- Real physical C2 Poisson equations, genuine physical bounds, and shrinking
interior scales produce the exact hypotheses of growing-domain compactness. -/
theorem physical_poisson_growing_local_bounds {Ω:Set E}
    (u f:ℕ→E→ℝ) (ξ:ℕ→E) (δ:ℕ→ℝ) {ρ M D:ℝ}
    (hρ:0<ρ) (hδ:∀n,0<δ n) (hl:Tendsto δ atTop (𝓝 0))
    (hball:∀n,ball (ξ n) ρ⊆Ω) (hM:0≤M) (_hD:0≤D)
    (hu:∀n,ContDiffOn ℝ 2 (u n) Ω) (hf:∀n,ContinuousOn (f n) Ω)
    (he:∀n x,x∈Ω→-Laplacian.laplacian (u n) x=f n x)
    (hv:∀n x,x∈Ω→|u n x|≤M) (hb:∀n x,x∈Ω→(δ n)^2*|f n x|≤D) :
    ∀R:ℝ,0<R→∃L:ℝ,0≤L ∧ ∀ᶠn in atTop,
      ContDiffOn ℝ 2 (fun y=>u n (ξ n+δ n•y)) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (fun y=>(δ n)^2*f n (ξ n+δ n•y)) (volume.restrict (ball 0 R)) ∧
      (∀y∈ball (0:E) R,-Laplacian.laplacian (fun z=>u n (ξ n+δ n•z)) y=
        (δ n)^2*f n (ξ n+δ n•y)) ∧
      (∀ᵐy ∂volume.restrict (ball 0 R),|(δ n)^2*f n (ξ n+δ n•y)|≤L) ∧
      (∀y∈ball (0:E) R,|u n (ξ n+δ n•y)|≤L) := by
  intro R hR
  refine ⟨max M D,hM.trans (le_max_left _ _),?_⟩
  filter_upwards [shrinking_scale_eventually_maps_ball hρ hδ hl hball (2*R)] with n hn
  have hmap:MapsTo (fun y:E=>ξ n+δ n•y) (ball 0 (2*R)) Ω := fun y hy=>hn (ball_subset_closedBall hy)
  have hm:MapsTo (fun y:E=>ξ n+δ n•y) (ball 0 R) Ω :=
    fun y hy=>hmap (ball_subset_ball (by linarith) hy)
  have hres:=rescaled_classical_poisson (hu n) (he n) (ξ n) (hδ n) hmap
  have hcont:Continuous (fun y:E=>ξ n+δ n•y) :=
    continuous_const.add (continuous_id.const_smul (δ n))
  have hfc:ContinuousOn (fun y:E=>(δ n)^2*f n (ξ n+δ n•y)) (ball 0 R) :=
    continuousOn_const.mul ((hf n).comp hcont.continuousOn hm)
  refine ⟨hres.1,hfc.aestronglyMeasurable measurableSet_ball,?_,?_,?_⟩
  · intro y hy
    exact hres.2 y (ball_subset_ball (by linarith) hy)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact (hb n _ (hm hy)).trans (le_max_right _ _)
  · intro y hy
    exact (hv n _ (hm hy)).trans (le_max_left _ _)

/-- One actual rescaled physical pair has a common all-radius C1 subsequence;
its global pair bound and actual derivative convergence are retained. -/
theorem growing_physical_pair_C1_subsequence {Ω:Set E} {α ρ M D:ℝ}
    (hα:0<α) (hα1:α<1) (hρ:0<ρ) (hM:0≤M) (hD:0≤D)
    (u v f g:ℕ→E→ℝ) (ξ:ℕ→E) (δ:ℕ→ℝ)
    (hδ:∀n,0<δ n) (hl:Tendsto δ atTop (𝓝 0))
    (hball:∀n,ball (ξ n) ρ⊆Ω)
    (hu:∀n,ContDiffOn ℝ 2 (u n) Ω) (hv:∀n,ContDiffOn ℝ 2 (v n) Ω)
    (hf:∀n,ContinuousOn (f n) Ω) (hg:∀n,ContinuousOn (g n) Ω)
    (he:∀n x,x∈Ω→-Laplacian.laplacian (u n) x=f n x ∧
      -Laplacian.laplacian (v n) x=g n x)
    (hval:∀n x,x∈Ω→|u n x|+|v n x|≤M)
    (hsrc:∀n x,x∈Ω→(δ n)^2*(|f n x|+|g n x|)≤D) :
    ∃U V:E→ℝ,∃φ:ℕ→ℕ,StrictMono φ ∧ ContDiff ℝ 1 U ∧ ContDiff ℝ 1 V ∧
      (∀x,|U x|+|V x|≤M) ∧
      ∀R:ℝ,TendstoUniformlyOn (fun n y=>u (φ n) (ξ (φ n)+δ (φ n)•y)) U atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n y=>v (φ n) (ξ (φ n)+δ (φ n)•y)) V atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>u (φ n) (ξ (φ n)+δ (φ n)•y)))
          (fderiv ℝ U) atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>v (φ n) (ξ (φ n)+δ (φ n)•y)))
          (fderiv ℝ V) atTop (closedBall 0 R) := by
  have huL:=physical_poisson_growing_local_bounds u f ξ δ hρ hδ hl hball hM hD hu hf
    (fun n x hx=>(he n x hx).1)
    (fun n x hx=>(le_add_of_nonneg_right (abs_nonneg _)).trans (hval n x hx))
    (fun n x hx=>(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg _))
      (sq_nonneg (δ n))).trans (hsrc n x hx))
  have hvL:=physical_poisson_growing_local_bounds v g ξ δ hρ hδ hl hball hM hD hv hg
    (fun n x hx=>(he n x hx).2)
    (fun n x hx=>(le_add_of_nonneg_left (abs_nonneg _)).trans (hval n x hx))
    (fun n x hx=>(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
      (sq_nonneg (δ n))).trans (hsrc n x hx))
  obtain ⟨U,V,φ,hφ,hUC,hVC,hL⟩:=growing_poisson_pair_C1_subsequence hα hα1
    (fun n y=>u n (ξ n+δ n•y)) (fun n y=>v n (ξ n+δ n•y))
    (fun n y=>(δ n)^2*f n (ξ n+δ n•y)) (fun n y=>(δ n)^2*g n (ξ n+δ n•y)) huL hvL
  have hbnd:∀x,|U x|+|V x|≤M := by
    apply local_uniform_pair_bound (fun R=>(hL R).1) (fun R=>(hL R).2.1)
    intro R _hR
    filter_upwards [hφ.tendsto_atTop.eventually (shrinking_scale_eventually_maps_ball hρ hδ hl hball R)] with n hn y hy
    exact hval (φ n) _ (hn hy)
  exact ⟨U,V,φ,hφ,hUC,hVC,hbnd,hL⟩

end RadialPower.ProjectedLinear
