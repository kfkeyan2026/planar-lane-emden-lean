import SignedGreenNewtonPoissonIdentity
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.SignedGreen
open DifferentialGeometry.Analysis RadialPower.ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Integration by parts needs only C1 regularity of the potential: the
second derivatives lie on the actual smooth compact test. -/
theorem classical_C1_laplacian_test {N φ : E → ℝ}
    (hN : ContDiff ℝ 1 N) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ) :
    (∫ x,⟪DeGiorgi.smoothGradField N x,DeGiorgi.smoothGradField φ x⟫_ℝ) =
      -(∫ x,N x*Laplacian.laplacian φ x) := by
  let D (i : Fin 2) (x : E) := fderiv ℝ φ x (EuclideanSpace.single i 1)
  let V (i : Fin 2) (x : E) := fderiv ℝ N x (EuclideanSpace.single i 1)
  have hD (i : Fin 2) : ContDiff ℝ ∞ (D i) :=
    (hφ.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have hDc (i : Fin 2) : HasCompactSupport (D i) := hcφ.fderiv_apply ℝ _
  have hw (i : Fin 2) :
      (∫ x,V i x*D i x)=-(∫ x,N x*fderiv ℝ (D i) x (EuclideanSpace.single i 1)) := by
    have ht := DeGiorgi.HasWeakPartialDeriv.of_contDiff (i:=i) isOpen_univ hN
      (D i) (hD i) (hDc i) (subset_univ _)
    simp only [Measure.restrict_univ] at ht
    change (∫ x,N x*fderiv ℝ (D i) x (EuclideanSpace.single i 1)) =
      -(∫ x,V i x*D i x) at ht
    linarith
  have hleftI (i : Fin 2) : Integrable (fun x=>V i x*D i x) :=
    (((hN.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hD i).continuous).integrable_of_hasCompactSupport (hDc i).mul_left
  have hrightI (i : Fin 2) : Integrable
      (fun x=>N x*fderiv ℝ (D i) x (EuclideanSpace.single i 1)) :=
    (hN.continuous.mul (((hD i).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hDc i).fderiv_apply ℝ _).mul_left
  calc
    _ = ∫ x,∑ i : Fin 2,V i x*D i x := by
      apply integral_congr_ae
      filter_upwards with x
      simp [DeGiorgi.smoothGradField,PiLp.inner_apply,RCLike.inner_apply,V,D,mul_comm]
    _ = ∑ i : Fin 2,∫ x,V i x*D i x := integral_finsetSum _ (fun i _=>hleftI i)
    _ = -(∑ i : Fin 2,∫ x,N x*fderiv ℝ (D i) x (EuclideanSpace.single i 1)) := by
      simp only [hw,Finset.sum_neg_distrib]
    _ = -(∫ x,∑ i : Fin 2,N x*fderiv ℝ (D i) x (EuclideanSpace.single i 1)) := by
      rw [integral_finsetSum _ (fun i _=>hrightI i)]
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with x
      rw [laplacian_eq_coordinate_sum
        ((hφ.of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))).contDiffAt)]
      simp only [Finset.mul_sum,D]

/-- The same Newton C1 extension satisfies the actual smooth-test weak
Poisson equation on any bounded open subdomain of the support ball. -/
theorem newton_extension_smooth_test {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {R : ℝ} (hR : 0<R) (hΩR : Ω⊆closedBall 0 R)
    {g : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, y∉closedBall 0 R → g y=0)
    {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    (he : EqOn N (newtonPotential g) (closedBall 0 R))
    (wN : DeGiorgi.MemW1pWitness 2 N Ω)
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω,⟪wN.weakGrad x,DeGiorgi.smoothGradField φ x⟫_ℝ)=∫ x in Ω,g x*φ x := by
  have hwe := DeGiorgi.MemW1pWitness.ae_eq hΩ wN (contDiffWitness hΩ hΩb hN)
  have hgradout (x : E) (hx : x∉Ω) : DeGiorgi.smoothGradField φ x=0 := by
    have hxt : x∉tsupport φ := fun ht=>hx (hφ.2.2 ht)
    ext i
    simp only [DeGiorgi.smoothGradField,PiLp.toLp_apply,fderiv_of_notMem_tsupport ℝ hxt,
      _root_.zero_apply,PiLp.zero_apply]
  have hL : (∫ x in Ω,⟪DeGiorgi.smoothGradField N x,DeGiorgi.smoothGradField φ x⟫_ℝ)=
      ∫ x,⟪DeGiorgi.smoothGradField N x,DeGiorgi.smoothGradField φ x⟫_ℝ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hgradout x hx]
    simp
  have hRight : (∫ x in Ω,g x*φ x)=∫ x,g x*φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun ht=>hx (hφ.2.2 ht)),mul_zero]
  have htest := (newton_extension_laplacian_test hR hg hs hN he
    (hφ.1.of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top)))
    hφ.2.1 (hφ.2.2.trans hΩR)).2.2
  calc
    _ = ∫ x in Ω,⟪DeGiorgi.smoothGradField N x,DeGiorgi.smoothGradField φ x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [hwe] with x hx
      rw [hx]
      rfl
    _ = _ := by
      rw [hL,classical_C1_laplacian_test hN hφ.1 hφ.2.1,htest,neg_neg,← hRight]

/-- The genuine forcing equation extends by already proved simultaneous H1
and L2 density to every H01 test; the Newton potential itself need not have
zero trace. -/
theorem newton_extension_all_h01 {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {R : ℝ} (hR : 0<R) (hΩR : Ω⊆closedBall 0 R)
    {g : E → ℝ} (hg : Integrable g) (hg2 : MemLp g 2 (volume.restrict Ω))
    (hs : ∀ᵐ y ∂volume, y∉closedBall 0 R → g y=0)
    {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    (he : EqOn N (newtonPotential g) (closedBall 0 R))
    (wN : DeGiorgi.MemW1pWitness 2 N Ω)
    (v : E → ℝ) (hv : DeGiorgi.MemH01 v Ω)
    (wv : DeGiorgi.MemW1pWitness 2 v Ω) :
    IntegrableOn (fun x=>g x*v x) Ω ∧
    (∫ x in Ω,⟪wN.weakGrad x,wv.weakGrad x⟫_ℝ)=∫ x in Ω,g x*v x := by
  refine ⟨hg2.integrable_mul wv.memLp,?_⟩
  rw [← identityCoeff_bilinear]
  apply l2_forcing_extends_to_h01 hΩ (identityCoeff Ω) hg2 wN (fun hφ=>?_) v hv wv
  rw [identityCoeff_bilinear]
  exact newton_extension_smooth_test hΩ hΩb hR hΩR hg hs hN he wN hφ

/-- Merely bounded data automatically supplies the required L2 forcing;
the C1 potential supplies its actual Sobolev witness. -/
theorem newton_extension_bounded_all_h01 {Ω : Set E} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {R : ℝ} (hR : 0<R) (hΩR : Ω⊆Metric.closedBall 0 R)
    {g : E → ℝ} (hg : Integrable g)
    (hs : ∀ᵐ y ∂volume, y∉Metric.closedBall 0 R → g y=0)
    {M : ℝ} (hb : ∀ᵐ y ∂volume, |g y|≤M)
    {N : E → ℝ} (hN : ContDiff ℝ 1 N)
    (he : EqOn N (newtonPotential g) (Metric.closedBall 0 R))
    (v : E → ℝ) (hv : DeGiorgi.MemH01 v Ω)
    (wv : DeGiorgi.MemW1pWitness 2 v Ω) :
    IntegrableOn (fun x=>g x*v x) Ω ∧
    (∫ x in Ω,⟪(contDiffWitness hΩ hΩb hN).weakGrad x,wv.weakGrad x⟫_ℝ)=
      ∫ x in Ω,g x*v x := by
  let : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hg2 : MemLp g 2 (volume.restrict Ω) :=
    MemLp.of_bound hg.aestronglyMeasurable.restrict M
      (by simpa only [Real.norm_eq_abs] using ae_restrict_of_ae hb)
  exact newton_extension_all_h01 hΩ hΩb hR hΩR hg hg2 hs hN he
    (contDiffWitness hΩ hΩb hN) v hv wv
end RadialPower.SignedGreen


