import SharpComplexNewtonLocalHolder
import SharpOddNewton
import DifferentialGeometry.Analysis.Elliptic.ComplexPlane.HalfDiskRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis

private theorem uniqueDiffOn_complex_closedHalfDisk {R : ℝ} (hR : 0<R) :
    UniqueDiffOn ℝ {z : ℂ | ‖z‖≤R ∧ 0≤z.im} := by
  have hc : Convex ℝ {z : ℂ | ‖z‖≤R ∧ 0≤z.im} := by
    convert! (convex_closedBall (0:ℂ) R).inter (convex_halfSpace_im_ge 0) using 1
    ext z
    simp only [mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right]
  apply uniqueDiffOn_convex hc
  let z : ℂ := ((R/2:ℝ):ℂ)*Complex.I
  have hn : ‖z‖=R/2 := by simp [z,hR.le]
  have hi : z.im=R/2 := by simp [z]
  have ho : IsOpen {w : ℂ | ‖w‖<R ∧ 0<w.im} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact mem_of_superset (ho.mem_nhds (show ‖z‖<R ∧ 0<z.im by rw [hn,hi]; constructor <;> linarith))
    (fun w hw=>⟨hw.1.le,hw.2.le⟩)

/-- Flat Dirichlet Schauder gain for the same literal odd Newton integral.
The source is Holder only on the closed upper half-disk; its odd extension
may jump across the boundary and is never assumed to be globally Holder. -/
theorem odd_newton_flat_holder_extension {f : ℂ → ℝ} {r R : ℝ}
    (hr : 0<r) (hrR : r<R)
    (hg : Integrable (oddReflection f))
    (hs : ∀ᵐ y ∂volume,y∉closedBall 0 R → oddReflection f y=0)
    {M : ℝ} (hM : 0≤M) (hb : ∀ᵐ y ∂volume,|oddReflection f y|≤M)
    {α K : ℝ≥0} (hα : 0<α) (hα1 : α<1)
    (hf : HolderOnWith K α f {z : ℂ | ‖z‖≤R ∧ 0≤z.im}) :
    ∃ u : ℂ → ℝ, HasCompactSupport u ∧ ContDiff ℝ 2 u ∧
      (∃ C : ℝ≥0,HolderWith C α (iteratedFDeriv ℝ 2 u)) ∧
      EqOn u (logarithmicPotential (oddReflection f)) {z : ℂ | ‖z‖≤r ∧ 0≤z.im} ∧
      (∀ x : ℝ, ‖(x:ℂ)‖≤r → u (x:ℂ)=0) ∧
      ∀ z : ℂ, ‖z‖<r → 0<z.im → -Laplacian.laplacian u z=f z := by
  have hR : 0<R := hr.trans hrR
  obtain ⟨C,hC,hCN⟩ := complex_bounded_newton_C1_holder_extension hR
    (show 0<(α:ℝ) from hα) (show (α:ℝ)<1 from hα1)
  obtain ⟨N,hN,he,hD⟩ := hCN (oddReflection f) hg hs M hM hb
  let S : Set ℂ := {z : ℂ | ‖z‖≤R ∧ 0≤z.im}
  let O : Set ℂ := {z : ℂ | ‖z‖<R ∧ 0<z.im}
  have hO : IsOpen O := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hOb : O⊆closedBall 0 R := fun z hz=>by simpa only [mem_closedBall,dist_zero_right] using hz.1.le
  have hfO : HolderOnWith K α (oddReflection f) O := by
    intro x hx y hy
    rw [oddReflection_of_im_pos f hx.2,oddReflection_of_im_pos f hy.2]
    exact hf x ⟨hx.1.le,hx.2.le⟩ y ⟨hy.1.le,hy.2.le⟩
  obtain ⟨hN2,hPDE⟩ := complex_newton_extension_holder_interior hO hR hOb hg hs hN he hα hα1 hfO
  have hz (x : ℝ) (hx : ‖(x:ℂ)‖≤R) : N (x:ℂ)=0 := by
    rw [he (by simpa only [mem_closedBall,dist_zero_right] using hx),
      logarithmicPotential_oddReflection_axis]
  have hfg (z : ℂ) (hn : ‖z‖<R) (hi : 0<z.im) : Laplacian.laplacian N z=(-f) z := by
    have ht := hPDE (show z∈O from ⟨hn,hi⟩)
    dsimp only at ht
    rw [oddReflection_of_im_pos f hi] at ht
    exact (neg_eq_iff_eq_neg.mp ht)
  have hUD : UniqueDiffOn ℝ S := uniqueDiffOn_complex_closedHalfDisk hR
  have hCM : 0≤C*M := mul_nonneg hC.le hM
  have hDH : HolderOnWith (Real.toNNReal (C*M)) α (fderivWithin ℝ N S) S := by
    intro x hx y hy
    rw [(hN.differentiable (by norm_num) x).fderivWithin (hUD x hx),
      (hN.differentiable (by norm_num) y).fderivWithin (hUD y hy)]
    rw [edist_dist,edist_dist]
    calc
      _ ≤ ENNReal.ofReal (C*M*dist x y^(α:ℝ)) :=
        ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using hD x y hx.1 hy.1)
      _ = _ := by
        rw [ENNReal.ofReal_mul hCM,ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg]
        rfl
  have hfh : HolderOnWith K α (-f) S := by
    intro x hx y hy
    simpa only [Pi.neg_apply,edist_neg_neg] using hf x hx y hy
  obtain ⟨u,huc,hu2,huH,huN⟩ := exists_contDiff_two_extension_halfDisk_of_dirichlet
    hr hrR hN.contDiffOn hN2 hz hfg hα hα1 hfh hDH
  refine ⟨u,huc,hu2,huH,?_,?_,?_⟩
  · intro x hx
    rw [huN hx,he (by simpa only [mem_closedBall,dist_zero_right] using hx.1.trans hrR.le)]
  · intro x hx
    rw [huN ⟨hx,by simp⟩,hz x (hx.trans hrR.le)]
  · intro z hn hi
    have heq : u =ᶠ[𝓝 z] N := by
      have hop : IsOpen {w : ℂ | ‖w‖<r ∧ 0<w.im} :=
        (isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt continuous_const Complex.continuous_im)
      filter_upwards [hop.mem_nhds (show ‖z‖<r ∧ 0<z.im from ⟨hn,hi⟩)] with w hw
      exact huN ⟨hw.1.le,hw.2.le⟩
    rw [(laplacian_congr_nhds heq).eq_of_nhds,hfg z (hn.trans hrR) hi]
    simp only [Pi.neg_apply,neg_neg]

end RadialPower.SharpSchauder
