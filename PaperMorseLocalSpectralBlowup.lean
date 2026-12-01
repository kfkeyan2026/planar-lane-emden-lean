import LinearGrowingPhysicalCompactness
import LinearGrowingPoissonCompactness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Supremum-normalized actual weighted eigenfunctions have a genuine
entire C2 spectral blow-up limit at shrinking interior scales. Local uniform
coefficient convergence supplies every needed local bound; no global scaled
coefficient bound or comparability of different core scales is required. -/
theorem scalar_local_spectral_blowup {Ω:Set E} {ρ lam:ℝ}
    (hρ:0<ρ) (u a:ℕ→E→ℝ) (ξ:ℕ→E) (δ μ:ℕ→ℝ)
    (hδ:∀n,0<δ n) (hδt:Tendsto δ atTop (𝓝 0))
    (hμ:∀n,μ n∈Icc (0:ℝ) 1) (hμt:Tendsto μ atTop (𝓝 lam))
    (hball:∀n,ball (ξ n) ρ⊆Ω)
    (hu:∀n,ContDiffOn ℝ 2 (u n) Ω) (ha:∀n,ContinuousOn (a n) Ω)
    (he:∀n x,x∈Ω→-Laplacian.laplacian (u n) x=μ n*(a n x*u n x))
    (hval:∀n x,x∈Ω→|u n x|≤1)
    {A:E→ℝ} (hA:ContDiff ℝ 1 A)
    (hAl:∀R:ℝ,TendstoUniformlyOn (fun n y=>(δ n)^2*a n (ξ n+δ n•y)) A atTop (closedBall 0 R)):
    ∃U:E→ℝ,∃φ:ℕ→ℕ,StrictMono φ ∧ContDiff ℝ 2 U ∧
      (∀x,|U x|≤1) ∧(∀x,-Laplacian.laplacian U x=lam*(A x*U x)) ∧
      ∀R:ℝ,TendstoUniformlyOn (fun n y=>u (φ n) (ξ (φ n)+δ (φ n)•y)) U atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>u (φ n) (ξ (φ n)+δ (φ n)•y)))
          (fderiv ℝ U) atTop (closedBall 0 R):=by
  let f:=fun n x=>μ n*(a n x*u n x)
  have hf:∀n,ContinuousOn (f n) Ω:=fun n=>((ha n).mul (hu n).continuousOn).const_mul (μ n)
  have hloc:∀R:ℝ,0<R→∃C:ℝ,0≤C ∧ ∀ᶠn in atTop,
      ContDiffOn ℝ 2 (fun y=>u n (ξ n+δ n•y)) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (fun y=>(δ n)^2*f n (ξ n+δ n•y)) (volume.restrict (ball 0 R)) ∧
      (∀y∈ball (0:E) R,-Laplacian.laplacian (fun z=>u n (ξ n+δ n•z)) y=
        (δ n)^2*f n (ξ n+δ n•y)) ∧
      (∀ᵐy ∂volume.restrict (ball 0 R),|(δ n)^2*f n (ξ n+δ n•y)|≤C) ∧
      (∀y∈ball (0:E) R,|u n (ξ n+δ n•y)|≤C):=by
    intro R hR
    obtain ⟨B,hB⟩:=(isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hA.continuous.continuousOn
    have hbound:∀ᶠn in atTop,∀y∈closedBall (0:E) R,
        ‖(δ n)^2*a n (ξ n+δ n•y)‖≤B+1:=
      (uniformContinuous_norm.comp_tendstoUniformlyOn (hAl R)).eventually_forall_le
        (by linarith : B<B+1) hB
    refine ⟨max 1 (B+1),le_trans zero_le_one (le_max_left _ _),?_⟩
    filter_upwards [shrinking_scale_eventually_maps_ball hρ hδ hδt hball (2*R),hbound]
      with n hn hb
    have hmap:MapsTo (fun y:E=>ξ n+δ n•y) (ball 0 (2*R)) Ω:=
      fun y hy=>hn (ball_subset_closedBall hy)
    have hm:MapsTo (fun y:E=>ξ n+δ n•y) (ball 0 R) Ω:=
      fun y hy=>hmap (ball_subset_ball (by linarith) hy)
    have hr:=rescaled_classical_poisson (hu n) (he n) (ξ n) (hδ n) hmap
    have hcont:Continuous (fun y:E=>ξ n+δ n•y):=
      continuous_const.add (continuous_id.const_smul (δ n))
    have hfc:ContinuousOn (fun y:E=>(δ n)^2*f n (ξ n+δ n•y)) (ball 0 R):=
      continuousOn_const.mul ((hf n).comp hcont.continuousOn hm)
    refine ⟨hr.1,hfc.aestronglyMeasurable measurableSet_ball,?_,?_,?_⟩
    · intro y hy
      exact hr.2 y (ball_subset_ball (by linarith) hy)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hv:μ n*|u n (ξ n+δ n•y)|≤1:=
        (mul_le_mul_of_nonneg_left (hval n _ (hm hy)) (hμ n).1).trans
          (by simpa using (hμ n).2)
      have heq:(δ n)^2*f n (ξ n+δ n•y)=
          ((δ n)^2*a n (ξ n+δ n•y))*(μ n*u n (ξ n+δ n•y)):=by dsimp only[f]; ring
      rw [heq,abs_mul,abs_mul (μ n),abs_of_nonneg (hμ n).1]
      calc
        _ ≤ |(δ n)^2*a n (ξ n+δ n•y)| * 1:=mul_le_mul_of_nonneg_left hv (abs_nonneg _)
        _ ≤ B+1 := by simpa only[Real.norm_eq_abs,mul_one] using hb y (ball_subset_closedBall hy)
        _ ≤ max 1 (B+1) := le_max_right _ _
    · intro y hy
      exact (hval n _ (hm hy)).trans (le_max_left _ _)
  obtain ⟨U,φ,hφ,hU,hL⟩:=growing_poisson_C1_subsequence
    (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)
    (fun n y=>u n (ξ n+δ n•y)) (fun n y=>(δ n)^2*f n (ξ n+δ n•y)) hloc
  have hB:∀R:ℝ,TendstoUniformlyOn
      (fun n y=>μ (φ n)*((δ (φ n))^2*a (φ n) (ξ (φ n)+δ (φ n)•y)))
      (fun y=>lam*A y) atTop (closedBall 0 R):=
    local_uniform_product continuous_const hA.continuous
      (fun R=>(hμt.comp hφ.tendsto_atTop).tendstoUniformlyOn_const (closedBall 0 R))
      (fun R=>(hAl R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop)
  have hsource:∀R:ℝ,TendstoUniformlyOn
      (fun n y=>(δ (φ n))^2*f (φ n) (ξ (φ n)+δ (φ n)•y))
      (fun y=>lam*(A y*U y)) atTop (closedBall 0 R):=by
    have hh:=local_uniform_product (continuous_const.mul hA.continuous) hU.continuous hB (fun R=>(hL R).1)
    intro R
    convert! hh R using 1
    · ext n y
      dsimp only[f]
      ring
    · ext y
      simp only [Pi.mul_apply]
      ring
  have hreg:∀R:ℝ,0<R→∀ᶠn in atTop,
      ContDiffOn ℝ 2 (fun y=>u (φ n) (ξ (φ n)+δ (φ n)•y)) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (fun y=>(δ (φ n))^2*f (φ n) (ξ (φ n)+δ (φ n)•y)) (volume.restrict (ball 0 R)) ∧
      ∀y∈ball (0:E) R,-Laplacian.laplacian (fun z=>u (φ n) (ξ (φ n)+δ (φ n)•z)) y=
        (δ (φ n))^2*f (φ n) (ξ (φ n)+δ (φ n)•y):=by
    intro R hR
    obtain ⟨_,_,hh⟩:=hloc R hR
    exact (hφ.tendsto_atTop.eventually hh).mono fun n hn=>⟨hn.1,hn.2.1,hn.2.2.1⟩
  obtain ⟨hU2,hPDE⟩:=poisson_local_uniform_limit_classical
    (fun n y=>u (φ n) (ξ (φ n)+δ (φ n)•y))
    (fun n y=>(δ (φ n))^2*f (φ n) (ξ (φ n)+δ (φ n)•y))
    hU.continuous (contDiff_const.mul (hA.mul hU)) (fun R=>(hL R).1) hsource hreg
  refine ⟨U,φ,hφ,hU2,?_,hPDE,hL⟩
  intro x
  have hx:x∈closedBall (0:E) (‖x‖+1):=by simp only[mem_closedBall,dist_zero_right]; linarith
  apply le_of_tendsto (((hL _).1.tendsto_at hx).abs)
  filter_upwards [hφ.tendsto_atTop.eventually
    (shrinking_scale_eventually_maps_ball hρ hδ hδt hball (‖x‖+1))] with n hn
  exact hval (φ n) _ (hn hx)

end PlanarArxiv.GroundStateEnergy
