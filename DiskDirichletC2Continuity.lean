import DiskDirichletSelectedProfiles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology
noncomputable section
namespace DiskRadialFamily

theorem uniform_on_unitRadius {α : Type*} [TopologicalSpace α]
    {f : α → ℝ → ℝ} (hc : Continuous (fun a : α × UnitRadius => f a.1 a.2))
    (a₀ : α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a in 𝓝 a₀, ∀ r ∈ Icc 0 1, |f a r-f a₀ r| < ε := by
  let F : C(α × UnitRadius,ℝ) := ⟨fun a => f a.1 a.2,hc⟩
  have hh := Metric.tendsto_nhds.mp (F.curry.continuous.continuousAt (x:=a₀)) ε hε
  filter_upwards [hh] with a ha
  intro r hr
  have hd := ContinuousMap.dist_apply_le_dist (f:=F.curry a) (g:=F.curry a₀) (⟨r,hr⟩ : UnitRadius)
  change dist (f a r) (f a₀ r) ≤ dist (F.curry a) (F.curry a₀) at hd
  rw [Real.dist_eq] at hd
  exact hd.trans_lt ha

def selectedPlaneU (z : Exponents) (x : RadialLaplacian.Plane) : ℝ := selectedProfileU z ‖x‖
def selectedPlaneV (z : Exponents) (x : RadialLaplacian.Plane) : ℝ := selectedProfileV z ‖x‖

def selectedC2Distance (a b : Exponents) (x : RadialLaplacian.Plane) : ℝ :=
  |selectedPlaneU b x-selectedPlaneU a x|+|selectedPlaneV b x-selectedPlaneV a x|+
    ‖fderiv ℝ (selectedPlaneU b) x-fderiv ℝ (selectedPlaneU a) x‖+
    ‖fderiv ℝ (selectedPlaneV b) x-fderiv ℝ (selectedPlaneV a) x‖+
    ‖fderiv ℝ (fderiv ℝ (selectedPlaneU b)) x-fderiv ℝ (fderiv ℝ (selectedPlaneU a)) x‖+
    ‖fderiv ℝ (fderiv ℝ (selectedPlaneV b)) x-fderiv ℝ (fderiv ℝ (selectedPlaneV a)) x‖

theorem selected_plane_C2 (z : Exponents) :
    ContDiff ℝ 2 (selectedPlaneU z) ∧ ContDiff ℝ 2 (selectedPlaneV z) := by
  obtain ⟨⟨M,hM⟩,⟨N,hN⟩⟩ := selected_source_remainders z
  exact ⟨(selected_equations z).1.radial_contDiff_two (selected_initial_slopes z).1 hM,
    (selected_equations z).2.radial_contDiff_two (selected_initial_slopes z).2 hN⟩

/-- Uniform convergence of the actual functions, Frechet gradients and
Frechet Hessians on the closed unit disk. -/
theorem selected_C2_continuous (z₀ : Exponents) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀, ∀ x : RadialLaplacian.Plane, ‖x‖ ≤ 1 → selectedC2Distance z₀ z x < ε := by
  let η := ε/9
  have hη : 0 < η := div_pos hε (by norm_num)
  have hU := uniform_on_unitRadius continuous_selected_profiles.1 z₀ hη
  have hV := uniform_on_unitRadius continuous_selected_profiles.2 z₀ hη
  have hf := uniform_on_unitRadius continuous_selected_sources.1 z₀ hη
  have hg := uniform_on_unitRadius continuous_selected_sources.2 z₀ hη
  filter_upwards [hU,hV,hf,hg] with z hzU hzV hzf hzg
  have he := selected_equations z
  have he₀ := selected_equations z₀
  have hs := selected_initial_slopes z
  have hs₀ := selected_initial_slopes z₀
  obtain ⟨⟨M,hM⟩,⟨N,hN⟩⟩ := selected_source_remainders z
  obtain ⟨⟨M₀,hM₀⟩,⟨N₀,hN₀⟩⟩ := selected_source_remainders z₀
  have hfbound : ∀ r ∈ Icc 0 1, |selectedSourceU z r-selectedSourceU z₀ r| ≤ η :=
    fun r hr => (hzf r hr).le
  have hgbound : ∀ r ∈ Icc 0 1, |selectedSourceV z r-selectedSourceV z₀ r| ≤ η :=
    fun r hr => (hzg r hr).le
  intro x hx
  have hvU := hzU ‖x‖ ⟨norm_nonneg _,hx⟩
  have hvV := hzV ‖x‖ ⟨norm_nonneg _,hx⟩
  have hdU := he.1.planar_gradient_difference_bound he₀.1 hs.1 hs₀.1
    (show (0:ℝ)≤1 by norm_num) hfbound hx
  have hdV := he.2.planar_gradient_difference_bound he₀.2 hs.2 hs₀.2
    (show (0:ℝ)≤1 by norm_num) hgbound hx
  have hhU := he.1.planar_hessian_difference_bound he₀.1 hs.1 hs₀.1 hM hM₀ hη.le
    (show (0:ℝ)≤1 by norm_num) hfbound hx
  have hhV := he.2.planar_hessian_difference_bound he₀.2 hs.2 hs₀.2 hN hN₀ hη.le
    (show (0:ℝ)≤1 by norm_num) hgbound hx
  have hnorm := mul_le_mul_of_nonneg_left hx hη.le
  change |selectedPlaneU z x-selectedPlaneU z₀ x| < η at hvU
  change |selectedPlaneV z x-selectedPlaneV z₀ x| < η at hvV
  change ‖fderiv ℝ (selectedPlaneU z) x-fderiv ℝ (selectedPlaneU z₀) x‖ ≤ η/2*‖x‖ at hdU
  change ‖fderiv ℝ (selectedPlaneV z) x-fderiv ℝ (selectedPlaneV z₀) x‖ ≤ η/2*‖x‖ at hdV
  change ‖fderiv ℝ (fderiv ℝ (selectedPlaneU z)) x-fderiv ℝ (fderiv ℝ (selectedPlaneU z₀)) x‖ ≤ 5*η/2 at hhU
  change ‖fderiv ℝ (fderiv ℝ (selectedPlaneV z)) x-fderiv ℝ (fderiv ℝ (selectedPlaneV z₀)) x‖ ≤ 5*η/2 at hhV
  unfold selectedC2Distance
  dsimp [η] at *
  linarith

/-- Metric epsilon-delta form of the C2 continuity required in Proposition 6.1. -/
theorem selected_C2_continuity_delta (z₀ : Exponents) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : Exponents, dist z z₀ < δ →
      ∀ x : RadialLaplacian.Plane, ‖x‖ ≤ 1 → selectedC2Distance z₀ z x < ε := by
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (selected_C2_continuous z₀ hε)
  exact ⟨δ,hδ,fun z hz => hball hz⟩

end DiskRadialFamily
#print axioms DiskRadialFamily.uniform_on_unitRadius
#print axioms DiskRadialFamily.selected_plane_C2
#print axioms DiskRadialFamily.selected_C2_continuous
#print axioms DiskRadialFamily.selected_C2_continuity_delta


