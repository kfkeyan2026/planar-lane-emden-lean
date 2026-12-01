import PaperMulticoreActualHarnack
import LinearGrowingPairCompactness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE RadialPower.ProjectedLinear

/-- Local regularity and value/source bounds for the same normalized
actual solutions on their expanding physical domains. -/
theorem fixed_core_normalized_local_bounds {D : Domain} {p q : ℕ→ℝ}
    (Z : ∀n,Solution D (p n) (q n)) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (ξ : ℕ→Plane) (δ A B : ℕ→ℝ) (hδp : ∀n,0<δ n) (hAp : ∀n,0<A n) (hBp : ∀n,0<B n)
    (hB : ∀n,(Z n).v (ξ n)=B n)
    (hbalU : ∀n,(δ n)^2*q n*(B n)^(p n)/A n=1)
    (hbalV : ∀n,(δ n)^2*p n*(A n)^(q n)/B n=1)
    {a : Plane} (hξ : Tendsto ξ atTop (𝓝 a)) (hδ : Tendsto δ atTop (𝓝 0))
    {r C : ℝ} (hr : 0<r) (hC : 0≤C) (hball : closedBall a r⊆D.region)
    (hupper : ∀ᶠn in atTop,
      (∀x∈closedBall a r,q n*((Z n).u x/A n-1)≤C ∧ p n*((Z n).v x/B n-1)≤0) ∧
      |q n*((Z n).u (ξ n)/A n-1)|≤C) :
    let U := fun n y=>q n*((Z n).u (ξ n+δ n • y)/A n-1)
    let V := fun n y=>p n*((Z n).v (ξ n+δ n • y)/B n-1)
    ∀T>0,∃M≥0,∀ᶠn in atTop,
      ContDiffOn ℝ 2 (U n) (ball 0 (2*T)) ∧ ContDiffOn ℝ 2 (V n) (ball 0 (2*T)) ∧
      AEStronglyMeasurable (fun y=>RadialPower.powerSource (p n) (V n y)) (volume.restrict (ball 0 T)) ∧
      AEStronglyMeasurable (fun y=>RadialPower.powerSource (q n) (U n y)) (volume.restrict (ball 0 T)) ∧
      (∀y∈ball (0:Plane) T,-Laplacian.laplacian (U n) y=RadialPower.powerSource (p n) (V n y) ∧
        -Laplacian.laplacian (V n) y=RadialPower.powerSource (q n) (U n y)) ∧
      (∀y∈closedBall (0:Plane) T,|U n y|≤M ∧ |V n y|≤M) ∧
      (∀ᵐy ∂volume.restrict (ball (0:Plane) T),
        |RadialPower.powerSource (p n) (V n y)|≤M ∧ |RadialPower.powerSource (q n) (U n y)|≤M) := by
  dsimp only
  intro T hT
  let M := max (5*C+3*Real.exp C*T^2) (Real.exp C)
  have hM : 0≤M := (Real.exp_pos C).le.trans (le_max_right _ _)
  refine ⟨M,hM,?_⟩
  have hmaps := shrinking_affine_balls_eventually_inside hξ hδ hδp hr (by positivity : 0<4*T)
  have hcenter := center_ball_eventually_inside hξ hr
  have hsmall := hδ.eventually (gt_mem_nhds (show (0:ℝ)<r/(8*T) by positivity))
  filter_upwards [hupper,hmaps,hcenter,hsmall] with n hn hm hc hs
  have hsize : 4*T≤(r/2)/(δ n) := by
    apply (le_div_iff₀ (hδp n)).mpr
    have hh := (lt_div_iff₀ (by positivity : 0<8*T)).mp hs
    nlinarith
  have hh := actual_normalized_pair_harnack (Z n) (hp n) (hq n) (hδp n) (hAp n) (hBp n)
    (half_pos hr) hT hC (hc.trans hball) hsize (hbalU n) (hbalV n) (hB n)
    (fun y hy=>hn.1 _ (ball_subset_closedBall (hm y hy))) hn.2
  dsimp only at hh
  have hsub : ball (0:Plane) T⊆ball 0 (4*T) := ball_subset_ball (by linarith)
  have hsub2 : ball (0:Plane) T⊆ball 0 (2*T) := ball_subset_ball (by linarith)
  refine ⟨hh.1.mono (ball_subset_ball (by linarith)),hh.2.1.mono (ball_subset_ball (by linarith)),
    ?_,?_,?_,?_,?_⟩
  · exact ((RadialPower.powerSource_continuous (hp n)).comp_continuousOn
      (hh.2.1.continuousOn.mono hsub)).aestronglyMeasurable measurableSet_ball
  · exact ((RadialPower.powerSource_continuous (hq n)).comp_continuousOn
      (hh.1.continuousOn.mono hsub)).aestronglyMeasurable measurableSet_ball
  · intro y hy
    exact ⟨(hh.2.2.1 y (hsub2 hy)).1,(hh.2.2.1 y (hsub2 hy)).2.1⟩
  · intro y hy
    exact ⟨((hh.2.2.2 y hy).1).trans (le_max_left _ _),((hh.2.2.2 y hy).2).trans (le_max_left _ _)⟩
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hb := hh.2.2.1 y (hsub2 hy)
    rw [abs_of_nonneg hb.2.2.1,abs_of_nonneg hb.2.2.2.2.1]
    exact ⟨hb.2.2.2.1.trans (le_max_right _ _),hb.2.2.2.2.2.trans (le_max_right _ _)⟩

end PlanarArxiv.Multicore
