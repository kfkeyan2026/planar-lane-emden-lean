import SharpOddDiskDirichlet
import SharpFlatNewtonClosedGraph
import DifferentialGeometry.Analysis.Schauder.Holder.CompactRegularity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff NNReal ENNReal
namespace RadialPower.SharpSchauder
open SignedGreen ProjectionWeak DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem flatHalfDisk_convex (R : ℝ) : Convex ℝ (flatHalfDisk R) := by
  have he : flatHalfDisk R=closedBall (0:ℂ) R ∩ {z : ℂ | 0≤z.im} := by
    ext z
    simp [flatHalfDisk,mem_closedBall,dist_zero_right]
  rw [he]
  exact (convex_closedBall (0:ℂ) R).inter (convex_halfSpace_im_ge 0)

/-- Adding a genuinely analytic harmonic remainder to the same odd Newton
potential preserves its actual second within-derivatives at the diameter. -/
theorem flatNewton_add_analytic_halfDisk {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hr : 0<r) (hrR : r<R)
    (f : FlatHolderData α S) {U H : ℂ → ℝ}
    (hH : AnalyticOnNhd ℝ H (ball (0:ℂ) R))
    (he : EqOn U (fun x=>flatNewtonPotential f x+H x) (ball (0:ℂ) R)) :
    (∀ x∈ball (0:ℂ) R,0≤x.im →
      ContDiffWithinAt ℝ 2 U {z : ℂ | 0≤z.im} x) ∧
    ∃ C : ℝ≥0,HolderOnWith C α
      (iteratedFDerivWithin ℝ 2 U {z : ℂ | 0≤z.im}) (flatHalfDisk r) := by
  have hE (x : ℂ) (hx : x∈ball (0:ℂ) R) :
      U =ᶠ[𝓝 x] (fun z=>flatNewtonPotential f z+H z) :=
    Filter.mem_of_superset (isOpen_ball.mem_nhds hx) (fun y hy=>he hy)
  have hcn := flatNewtonPotential_contDiffOn hα hα1 f
  constructor
  · intro x hx hi
    exact ((hcn x hi).add (hH x hx).contDiffAt.contDiffWithinAt).congr_of_eventuallyEq
      ((hE x hx).filter_mono nhdsWithin_le_nhds) (he hx)
  · have hsub : flatHalfDisk r ⊆ ball (0:ℂ) R := by
      intro x hx
      simpa only [mem_ball,dist_zero_right] using hx.1.trans_lt hrR
    have hCH : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 H) (flatHalfDisk r) := by
      intro x hx
      exact ((show ContDiffAt ℝ 3 H x from (hH x (hsub hx)).contDiffAt).iteratedFDeriv_right
        (m:=1) (by norm_num)).contDiffWithinAt
    obtain ⟨B,hB⟩ := exists_holderWith_restrict_of_contDiffOn_isCompact
      (isCompact_flatHalfDisk r) (flatHalfDisk_convex r) hCH hα1.le
    have hBH := HolderWith.restrict_iff.mp hB
    obtain ⟨A,hA⟩ := compact_holder_oddNewton_within_hessian
      (supportedHolder_hasCompactSupport (isCompact_closedBall _ _) f)
      hα hα1 (supportedHolder_holderWith f) hr
    have hj (x : ℂ) (hx : x∈flatHalfDisk r) :
        iteratedFDerivWithin ℝ 2 U {z : ℂ | 0≤z.im} x=
        iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x+
        iteratedFDeriv ℝ 2 H x := by
      rw [((hE x (hsub hx)).filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq
        (he (hsub hx)) 2]
      rw [fun_iteratedFDerivWithin_add_apply (hcn x hx.2)
        (hH x (hsub hx)).contDiffAt.contDiffWithinAt complex_upper_uniqueDiff hx.2,
        iteratedFDerivWithin_eq_iteratedFDeriv complex_upper_uniqueDiff
          (hH x (hsub hx)).contDiffAt hx.2]
    refine ⟨A+B,?_⟩
    intro x hx y hy
    rw [hj x hx,hj y hy]
    calc
      _ ≤ edist (iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x)
          (iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} y)+
          edist (iteratedFDeriv ℝ 2 H x) (iteratedFDeriv ℝ 2 H y) := edist_add_add_le _ _ _ _
      _ ≤ (A:ℝ≥0∞)*edist x y^(α:ℝ)+(B:ℝ≥0∞)*edist x y^(α:ℝ) :=
        add_le_add (hA x hx y hy) (hBH x hx y hy)
      _ = ((A+B:ℝ≥0):ℝ≥0∞)*edist x y^(α:ℝ) := by rw [ENNReal.coe_add,add_mul]

/-- The already constructed disk Dirichlet solution has genuine C2,alpha
regularity on every smaller closed half-disk, for merely Holder forcing. -/
theorem supported_odd_disk_dirichlet_holder {α : ℝ≥0}
    (hα : 0<α) (hα1 : α<1) (S R : ℝ) (hR : 0<R) :
    ∃ C : ℝ,0<C ∧ ∀ f : FlatHolderData α S,
      ∃ P : E → ℝ,
        ContDiffOn ℝ 1 P (closedBall (0:E) R) ∧
        IsH01Poisson (ball (0:E) R)
          (oddReflection (fun z=>f.1 z) ∘ planeComplex) P ∧
        EqOn P (fun _=>0) (sphere (0:E) R) ∧
        (∀ x∈closedBall (0:E) R,x 1=0 → P x=0) ∧
        (∀ x∈closedBall (0:E) R,
          |P x|+‖fderivWithin ℝ P (closedBall (0:E) R) x‖≤C*‖f‖) ∧
        (∀ x∈ball (0:ℂ) R,0≤x.im →
          ContDiffWithinAt ℝ 2 (P ∘ planeComplex.symm) {z : ℂ | 0≤z.im} x) ∧
        (∀ r : ℝ,0<r → r<R → ∃ B : ℝ≥0,HolderOnWith B α
          (iteratedFDerivWithin ℝ 2 (P ∘ planeComplex.symm) {z : ℂ | 0≤z.im})
          (flatHalfDisk r)) := by
  obtain ⟨C,hC,hsol⟩ := supported_odd_disk_dirichlet hα S R hR
  refine ⟨C,hC,?_⟩
  intro f
  obtain ⟨P,N,hP,hPDE,hzero,haxis,hbound,_hN,he,hA⟩ := hsol f
  have hid : EqOn (P ∘ planeComplex.symm)
      (fun z=>flatNewtonPotential f z+(P (planeComplex.symm z)-N (planeComplex.symm z)))
      (ball (0:ℂ) R) := by
    intro z hz
    have hzE : planeComplex.symm z∈closedBall (0:E) R := by
      simpa only [mem_closedBall,dist_zero_right,planeComplex.symm.norm_map]
        using (show ‖z‖≤R from (mem_ball_zero_iff.mp hz).le)
    have hn := he hzE
    simp only [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply] at hn ⊢
    rw [hn]
    ring
  refine ⟨P,hP,hPDE,hzero,haxis,hbound,?_,?_⟩
  · exact (flatNewton_add_analytic_halfDisk hα hα1
      (show (0:ℝ)<R/2 by positivity) (show R/2<R by linarith) f hA hid).1
  · intro r hr hrR
    exact (flatNewton_add_analytic_halfDisk hα hα1 hr hrR f hA hid).2

end RadialPower.SharpSchauder
