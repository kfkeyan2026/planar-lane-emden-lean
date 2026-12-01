import LinearCompactH2PoissonSource
import ProjectionWeakForcingReduction
import ProjectionWeakVariationalPoisson
import SignedGreenPoissonAddition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace ContDiff

namespace RadialPower.SharpSchauder
open ProjectedLinear ProjectionWeak ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Compact support inside the domain gives genuine zero trace. The
second weak derivatives give the variational equation for every H01 test,
with every actual first-derivative witness. -/
theorem compactH2_isH01Poisson_of_trace {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hg : g =ᵐ[volume.restrict Ω] fun x => -(∑ i : Fin 2, (wd i).weakGrad x i)) :
    IsH01Poisson Ω g u := by
  let wr := w.restrict hΩ (subset_univ Ω)
  let wdr (i : Fin 2) := (wd i).restrict hΩ (subset_univ Ω)
  have hzero : DeGiorgi.MemH01 u Ω := by
    have hw : DeGiorgi.MemW1p (ENNReal.ofReal (2 : ℝ)) u Ω := by
      simpa using wr.memW1p
    simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ
      (by norm_num : (1 : ℝ) < 2) hw hc hs
  have ht : MemLp (fun x => -(∑ i : Fin 2, (wd i).weakGrad x i)) 2
      (volume.restrict Ω) :=
    (memLp_finsetSum _ (fun i _ => (wdr i).weakGrad_component_memLp i)).neg
  have hf : MemLp g 2 (volume.restrict Ω) := (memLp_congr_ae hg).mpr ht
  refine ⟨hzero, ?_⟩
  intro wu φ hφ wφ
  refine ⟨hf.integrable_mul wφ.memLp, ?_⟩
  have he := DeGiorgi.MemW1pWitness.ae_eq hΩ wu wr
  calc
    (∫ x in Ω, ⟪wu.weakGrad x, wφ.weakGrad x⟫_ℝ) =
        ∫ x in Ω, ⟪w.weakGrad x, wφ.weakGrad x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
      rfl
    _ = -(∫ x in Ω, (∑ i : Fin 2, (wd i).weakGrad x i) * φ x) :=
      sobolev_forcing_integral_H01 hΩ wdr hφ wφ
    _ = ∫ x in Ω, g x * φ x := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards [hg] with x hx
      rw [hx, neg_mul]

/-- A genuine distributional Poisson equation identifies the source with
the real weak Hessian trace, and therefore yields the full zero-boundary
variational equation. No source/Hessian identity is assumed. -/
theorem compactH2_isH01Poisson_of_distribution {Ω : Set E} (hΩ : IsOpen Ω)
    {u g : E → ℝ} (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hg : LocallyIntegrable g volume)
    (hp : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, g x * φ x)) :
    IsH01Poisson Ω g u := by
  have hu : ∀ x, x ∉ tsupport u → u x = 0 :=
    fun _ hx => image_eq_zero_of_notMem_tsupport hx
  have hsource := compactH2_poisson_source_ae (tsupport u) w wd hc hu hg hp
  have h00 := compactH2Second_ae (tsupport u) w wd hc hu 0 0
  have h11 := compactH2Second_ae (tsupport u) w wd hc hu 1 1
  have ht : g =ᵐ[volume] fun x => -(∑ i : Fin 2, (wd i).weakGrad x i) := by
    filter_upwards [hsource, h00, h11] with x hx hx00 hx11
    simpa only [compactH2NegativeLaplacian, Fin.sum_univ_two, hx00, hx11] using hx
  exact compactH2_isH01Poisson_of_trace hΩ hc hs w wd (ae_restrict_of_ae ht)

/-- In particular, an original compact H2 solution supported strictly
inside a disk is the actual disk Dirichlet solution for the same source. -/
theorem compactH2_disk_poisson {u g : E → ℝ} {R : ℝ}
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ ball (0 : E) R)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hg : LocallyIntegrable g volume)
    (hp : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, g x * φ x)) :
    IsH01Poisson (ball (0 : E) R) g u :=
  compactH2_isH01Poisson_of_distribution isOpen_ball hc hs w wd hg hp

theorem compactH2_disk_identification {u g P : E → ℝ} {R : ℝ}
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ ball (0 : E) R)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hg : LocallyIntegrable g volume)
    (hp : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, g x * φ x))
    (hP : IsH01Poisson (ball (0 : E) R) g P) :
    u =ᵐ[volume.restrict (ball (0 : E) R)] P :=
  (compactH2_disk_poisson hc hs w wd hg hp).ae_unique isOpen_ball isBounded_ball hP

/-- Continuous representatives are identified on the closed disk as well;
the disk boundary is never treated as an ordinary differentiability set. -/
theorem compactH2_disk_identification_closed {u g P : E → ℝ} {R : ℝ}
    (hR : 0 < R) (hc : HasCompactSupport u) (hs : tsupport u ⊆ ball (0 : E) R)
    (w : DeGiorgi.MemW1pWitness 2 u univ)
    (wd : ∀ i : Fin 2, DeGiorgi.MemW1pWitness 2 (fun x => w.weakGrad x i) univ)
    (hg : LocallyIntegrable g volume)
    (hp : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, u x * Laplacian.laplacian φ x) = -(∫ x, g x * φ x))
    (hP : IsH01Poisson (ball (0 : E) R) g P)
    (huC : ContinuousOn u (closedBall (0 : E) R))
    (hPC : ContinuousOn P (closedBall (0 : E) R)) :
    EqOn u P (closedBall (0 : E) R) := by
  have hu' : ContinuousOn u (closure (ball (0 : E) R)) := by
    simpa only [closure_ball (0 : E) (ne_of_gt hR)] using huC
  have hP' : ContinuousOn P (closure (ball (0 : E) R)) := by
    simpa only [closure_ball (0 : E) (ne_of_gt hR)] using hPC
  simpa only [closure_ball (0 : E) (ne_of_gt hR)] using
    SignedGreen.continuous_dirichlet_representatives_unique isOpen_ball isBounded_ball
      (compactH2_disk_poisson hc hs w wd hg hp) hP hu' hP'

end RadialPower.SharpSchauder
