import LinearGrowingPhysicalCompactness
import LinearLimitNormalization

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology ContDiff
namespace RadialPower.LinearInverse
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine physical equations with their actual rescaled coefficient limits
produce one bounded global C2 pair solving the manuscript limiting system.
All maps into the physical domain and all limiting PDEs are derived. -/
theorem growing_physical_canonical_pair {Ω:Set E} {α ρ M D κ:ℝ}
    (hα:0<α) (hα1:α<1) (hρ:0<ρ) (hM:0≤M) (hD:0≤D)
    (u v A B F G:ℕ→E→ℝ) (ξ:ℕ→E) (δ:ℕ→ℝ)
    (hδ:∀n,0<δ n) (hl:Tendsto δ atTop (𝓝 0))
    (hball:∀n,ball (ξ n) ρ⊆Ω)
    (hu:∀n,ContDiffOn ℝ 2 (u n) Ω) (hv:∀n,ContDiffOn ℝ 2 (v n) Ω)
    (hA:∀n,ContinuousOn (A n) Ω) (hB:∀n,ContinuousOn (B n) Ω)
    (hF:∀n,ContinuousOn (F n) Ω) (hG:∀n,ContinuousOn (G n) Ω)
    (he:∀n x,x∈Ω→-Laplacian.laplacian (u n) x=A n x*v n x+F n x ∧
      -Laplacian.laplacian (v n) x=B n x*u n x+G n x)
    (hval:∀n x,x∈Ω→|u n x|+|v n x|≤M)
    (hsrc:∀n x,x∈Ω→(δ n)^2*(|A n x*v n x+F n x|+|B n x*u n x+G n x|)≤D)
    (hAl:∀R:ℝ,TendstoUniformlyOn (fun n y=>(δ n)^2*A n (ξ n+δ n•y))
      (fun y=>translationCoefficientU κ/translationCoefficientV κ*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v ‖y‖)) atTop (closedBall 0 R))
    (hBl:∀R:ℝ,TendstoUniformlyOn (fun n y=>(δ n)^2*B n (ξ n+δ n•y))
      (fun y=>translationCoefficientV κ/translationCoefficientU κ*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u ‖y‖)) atTop (closedBall 0 R))
    (hFl:∀R:ℝ,TendstoUniformlyOn (fun n y=>(δ n)^2*F n (ξ n+δ n•y))
      (fun _=>0) atTop (closedBall 0 R))
    (hGl:∀R:ℝ,TendstoUniformlyOn (fun n y=>(δ n)^2*G n (ξ n+δ n•y))
      (fun _=>0) atTop (closedBall 0 R)) :
    ∃U V:E→ℝ,∃φ:ℕ→ℕ,StrictMono φ ∧ ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧
      (∀x,|U x|+|V x|≤M) ∧
      (∀x,-Laplacian.laplacian U x=translationCoefficientU κ/translationCoefficientV κ*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ)).v ‖x‖)*V x) ∧
      (∀x,-Laplacian.laplacian V x=translationCoefficientV κ/translationCoefficientU κ*
        Real.exp ((globalSolution (massRatioParameter globalSolution κ)).u ‖x‖)*U x) ∧
      ∀R:ℝ,TendstoUniformlyOn (fun n y=>u (φ n) (ξ (φ n)+δ (φ n)•y)) U atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n y=>v (φ n) (ξ (φ n)+δ (φ n)•y)) V atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>u (φ n) (ξ (φ n)+δ (φ n)•y)))
          (fderiv ℝ U) atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>v (φ n) (ξ (φ n)+δ (φ n)•y)))
          (fderiv ℝ V) atTop (closedBall 0 R) := by
  let f:=fun n x=>A n x*v n x+F n x
  let g:=fun n x=>B n x*u n x+G n x
  have hf:∀n,ContinuousOn (f n) Ω := fun n=>((hA n).mul (hv n).continuousOn).add (hF n)
  have hg:∀n,ContinuousOn (g n) Ω := fun n=>((hB n).mul (hu n).continuousOn).add (hG n)
  obtain ⟨U,V,φ,hφ,hUC,hVC,hbound,hL⟩:=growing_physical_pair_C1_subsequence hα hα1 hρ hM hD
    u v f g ξ δ hδ hl hball hu hv hf hg he hval hsrc
  have hr:∀R:ℝ,0<R→∀ᶠn in atTop,
      ContDiffOn ℝ 2 (fun y=>u (φ n) (ξ (φ n)+δ (φ n)•y)) (ball 0 (2*R)) ∧
      ContDiffOn ℝ 2 (fun y=>v (φ n) (ξ (φ n)+δ (φ n)•y)) (ball 0 (2*R)) ∧
      AEStronglyMeasurable (fun y=>((δ (φ n))^2*A (φ n) (ξ (φ n)+δ (φ n)•y))*
        v (φ n) (ξ (φ n)+δ (φ n)•y)+(δ (φ n))^2*F (φ n) (ξ (φ n)+δ (φ n)•y))
        (volume.restrict (ball 0 R)) ∧
      AEStronglyMeasurable (fun y=>((δ (φ n))^2*B (φ n) (ξ (φ n)+δ (φ n)•y))*
        u (φ n) (ξ (φ n)+δ (φ n)•y)+(δ (φ n))^2*G (φ n) (ξ (φ n)+δ (φ n)•y))
        (volume.restrict (ball 0 R)) ∧
      (∀y∈ball (0:E) R,-Laplacian.laplacian (fun z=>u (φ n) (ξ (φ n)+δ (φ n)•z)) y=
        ((δ (φ n))^2*A (φ n) (ξ (φ n)+δ (φ n)•y))*v (φ n) (ξ (φ n)+δ (φ n)•y)+
        (δ (φ n))^2*F (φ n) (ξ (φ n)+δ (φ n)•y)) ∧
      (∀y∈ball (0:E) R,-Laplacian.laplacian (fun z=>v (φ n) (ξ (φ n)+δ (φ n)•z)) y=
        ((δ (φ n))^2*B (φ n) (ξ (φ n)+δ (φ n)•y))*u (φ n) (ξ (φ n)+δ (φ n)•y)+
        (δ (φ n))^2*G (φ n) (ξ (φ n)+δ (φ n)•y)) := by
    intro R hR
    filter_upwards [hφ.tendsto_atTop.eventually
      (shrinking_scale_eventually_maps_ball hρ hδ hl hball (2*R))] with n hn
    let X:E→E:=fun y=>ξ (φ n)+δ (φ n)•y
    have hc:Continuous X := continuous_const.add (continuous_id.const_smul (δ (φ n)))
    have hm:MapsTo X (ball 0 (2*R)) Ω := fun _ hy=>hn (ball_subset_closedBall hy)
    have hmR:MapsTo X (ball 0 R) Ω := fun _ hy=>hm (ball_subset_ball (by linarith) hy)
    have hru:=rescaled_classical_poisson (hu (φ n)) (fun x hx=>(he (φ n) x hx).1)
      (ξ (φ n)) (hδ (φ n)) hm
    have hrv:=rescaled_classical_poisson (hv (φ n)) (fun x hx=>(he (φ n) x hx).2)
      (ξ (φ n)) (hδ (φ n)) hm
    have hfu:ContinuousOn (fun y=>(δ (φ n))^2*f (φ n) (X y)) (ball 0 R) :=
      continuousOn_const.mul ((hf (φ n)).comp hc.continuousOn hmR)
    have hgv:ContinuousOn (fun y=>(δ (φ n))^2*g (φ n) (X y)) (ball 0 R) :=
      continuousOn_const.mul ((hg (φ n)).comp hc.continuousOn hmR)
    refine ⟨hru.1,hrv.1,?_,?_,?_,?_⟩
    · simpa only [f,X,mul_add,mul_assoc] using hfu.aestronglyMeasurable measurableSet_ball
    · simpa only [g,X,mul_add,mul_assoc] using hgv.aestronglyMeasurable measurableSet_ball
    · intro y hy
      simpa only [mul_add,mul_assoc] using hru.2 y (ball_subset_ball (by linarith) hy)
    · intro y hy
      simpa only [mul_add,mul_assoc] using hrv.2 y (ball_subset_ball (by linarith) hy)
  have hcoeff:=actual_limit_coefficients_C1 κ
  have hh:=coupled_local_uniform_limit_classical
    (fun n y=>u (φ n) (ξ (φ n)+δ (φ n)•y))
    (fun n y=>v (φ n) (ξ (φ n)+δ (φ n)•y))
    (fun n y=>(δ (φ n))^2*A (φ n) (ξ (φ n)+δ (φ n)•y))
    (fun n y=>(δ (φ n))^2*B (φ n) (ξ (φ n)+δ (φ n)•y))
    (fun n y=>(δ (φ n))^2*F (φ n) (ξ (φ n)+δ (φ n)•y))
    (fun n y=>(δ (φ n))^2*G (φ n) (ξ (φ n)+δ (φ n)•y))
    hUC hVC hcoeff.1 hcoeff.2 contDiff_const contDiff_const
    (fun R=>(hL R).1) (fun R=>(hL R).2.1)
    (fun R=>(hAl R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop)
    (fun R=>(hBl R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop)
    (fun R=>(hFl R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop)
    (fun R=>(hGl R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop) hr
  exact ⟨U,V,φ,hφ,hh.1,hh.2.1,hbound,
    by simpa only [add_zero] using hh.2.2.1,
    by simpa only [add_zero] using hh.2.2.2,hL⟩

end RadialPower.LinearInverse
