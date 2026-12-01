import TransportCorrectionCommutator
import LinearWeakPoissonDistribution

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff ENNReal
namespace RadialPower.TransportCorrection
open Residual.Spatial ProjectedLinear ProjectionWeak SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A compactly supported genuine C1 function and its distributional source
give the equation against all H01 tests, with every actual weak witness. -/
theorem compact_C1_isH01Poisson_of_distribution {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {v g : E → ℝ}
    (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Ω)
    (hg : MemLp g 2 (volume.restrict Ω))
    (hd : ∀φ : E → ℝ,DeGiorgi.IsSmoothTestOn Ω φ →
      (∫x in Ω,v x*Laplacian.laplacian φ x)=-(∫x in Ω,g x*φ x)) :
    IsH01Poisson Ω g v := by
  let w := contDiffWitness hΩ hb hv
  have hzero : DeGiorgi.MemH01 v Ω := by
    have hw : DeGiorgi.MemW1p (ENNReal.ofReal (2:ℝ)) v Ω := by simpa using w.memW1p
    simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ
      (by norm_num : (1:ℝ) < 2) hw hc hs
  apply isH01Poisson_of_compact_tests hΩ hg hzero
  intro wv φ hφ
  have h1 := weak_witness_laplacian_distribution hΩ hb wv hφ
  have h2 := hd φ hφ
  linarith

/-- A smooth compact transport cutoff localizes the real first derivative
of a C2 correction. Both the transported function and its proposed source
are genuine global functions, with regularity derived from their local data. -/
theorem compact_transport_derivative_data {Ω : Set E} (hΩ : IsOpen Ω)
    {u F ζ : E → ℝ} (hu : ContDiffOn ℝ 2 u Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hζ : ContDiff ℝ ∞ ζ) (hc : HasCompactSupport ζ) (hs : tsupport ζ ⊆ Ω)
    (i : Fin 2) :
    let v := fun x => ζ x*classicalPartial u i x
    let g := fun x => ζ x*classicalPartial F i x-transportCommutator ζ u i x
    ContDiff ℝ 1 v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω ∧
      Continuous g ∧ HasCompactSupport g := by
  dsimp only
  let v := fun x => ζ x*classicalPartial u i x
  let g := fun x => ζ x*classicalPartial F i x-transportCommutator ζ u i x
  have huD := classicalPartial_contDiffOn hΩ hu i
  have hζ1 : ContDiff ℝ 1 ζ := hζ.of_le (by simp)
  have hζ2 : ContDiff ℝ 2 ζ := hζ.of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  have hvzero (x:E) (hx:x∉tsupport ζ) : v =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    dsimp only [v]
    simp only [hy,Pi.zero_apply,zero_mul]
  have hgzero (x:E) (hx:x∉tsupport ζ) : g x=0 := by
    dsimp only [g]
    rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,
      transportCommutator_zero_of_constant_germ ζ u i x 0 (notMem_tsupport_iff_eventuallyEq.mp hx),sub_zero]
  have hvg : ContDiff ℝ 1 v := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈tsupport ζ
    · exact hζ1.contDiffAt.mul ((huD x (hs hx)).contDiffAt (hΩ.mem_nhds (hs hx)))
    · exact (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : E => (0:ℝ)) x).congr_of_eventuallyEq (hvzero x hx)
  have hsv : tsupport v ⊆ tsupport ζ := tsupport_mul_subset_left
  have hsg : tsupport g ⊆ tsupport ζ := by
    apply closure_minimal ?_ (isClosed_tsupport ζ)
    intro x hx
    by_contra hn
    exact hx (hgzero x hn)
  refine ⟨hvg,hc.isCompact.of_isClosed_subset (isClosed_tsupport v) hsv,hsv.trans hs,?_,
    hc.isCompact.of_isClosed_subset (isClosed_tsupport g) hsg⟩
  change Continuous g
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx:x∈tsupport ζ
  · have hux : ContDiffAt ℝ 1 (classicalPartial u i) x :=
      (huD x (hs hx)).contDiffAt (hΩ.mem_nhds (hs hx))
    have hFx : ContDiffAt ℝ 1 F x := (hF x (hs hx)).contDiffAt (hΩ.mem_nhds (hs hx))
    have hFD : ContinuousAt (classicalPartial F i) x :=
      (hFx.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const
    have hgrad : ContinuousAt (gradient ζ) x :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp
        (hζ2.contDiffAt.continuousAt_fderiv (by norm_num))
    have hcross : ContinuousAt (fun y => fderiv ℝ (classicalPartial u i) y (gradient ζ y)) x :=
      (hux.continuousAt_fderiv (by norm_num)).clm_apply hgrad
    change ContinuousAt (fun y => ζ y*classicalPartial F i y-
      -( -(2*fderiv ℝ (classicalPartial u i) y (gradient ζ y)+
        Laplacian.laplacian ζ y*classicalPartial u i y))) x
    exact (hζ1.continuous.continuousAt.mul hFD).sub
      (((continuousAt_const.mul hcross).add
        (hζ2.contDiffAt.continuousAt_laplacian.mul hux.continuousAt)).neg.neg)
  · apply (continuousAt_const : ContinuousAt (fun _ : E => (0:ℝ)) x).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport ζ).isOpen_compl.mem_nhds hx] with y hy
    exact hgzero y hy

end RadialPower.TransportCorrection
