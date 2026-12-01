import ProjectionHalfPlaneSobolevReflection
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology InnerProductSpace

noncomputable section

namespace RadialPower.ProjectionBoundaryRegularity

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem evenExtension_hasCompactSupport {f : E → ℝ}
    (hf : HasCompactSupport f) :
    HasCompactSupport (evenExtension f) := by
  have hcompact :
      IsCompact (tsupport f ∪ normalReflection '' tsupport f) :=
    hf.union (hf.image normalReflection.continuous)
  have hs :
      Function.support (evenExtension f) ⊆
        tsupport f ∪ normalReflection '' tsupport f := by
    intro x hx
    have hfx : f (foldNormal x) ≠ 0 := hx
    rcases le_total 0 (x 1) with hu | hl
    · apply Or.inl
      apply subset_closure
      change f x ≠ 0
      simpa only [foldNormal_eq_self hu] using hfx
    · apply Or.inr
      refine ⟨normalReflection x, ?_, ?_⟩
      · apply subset_closure
        change f (normalReflection x) ≠ 0
        simpa only [foldNormal_eq_reflection hl] using hfx
      · change normalReflectionFun (normalReflectionFun x) = x
        exact normalReflectionFun_involutive x
  exact hcompact.of_isClosed_subset isClosed_closure
    (closure_minimal hs hcompact.isClosed)

theorem euclidean_norm_le_coordinate_norms (v : E) :
    ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
  have hv :
      v = EuclideanSpace.single 0 (v 0) +
        EuclideanSpace.single 1 (v 1) := by
    ext i
    fin_cases i <;> simp
  calc
    ‖v‖ = ‖EuclideanSpace.single 0 (v 0) +
        EuclideanSpace.single 1 (v 1)‖ := congrArg norm hv
    _ ≤ ‖EuclideanSpace.single 0 (v 0)‖ +
        ‖EuclideanSpace.single 1 (v 1)‖ := norm_add_le _ _
    _ = ‖v 0‖ + ‖v 1‖ := by simp

theorem gradient_eLpNorm_le_coordinate_sum
    {p : ℝ≥0∞} (hp : 1 ≤ p) {G : E → E}
    (hG : ∀ i : Fin 2, MemLp (fun x => G x i) p volume) :
    eLpNorm (fun x => ‖G x‖) p volume ≤
      eLpNorm (fun x => G x 0) p volume +
        eLpNorm (fun x => G x 1) p volume := by
  calc
    eLpNorm (fun x => ‖G x‖) p volume ≤
        eLpNorm (fun x => ‖G x 0‖ + ‖G x 1‖) p volume := by
      apply eLpNorm_mono_ae_real
      filter_upwards [] with x
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        using euclidean_norm_le_coordinate_norms (G x)
    _ ≤ eLpNorm (fun x => ‖G x 0‖) p volume +
        eLpNorm (fun x => ‖G x 1‖) p volume :=
      eLpNorm_add_le (hG 0).aestronglyMeasurable.norm
        (hG 1).aestronglyMeasurable.norm hp
    _ = eLpNorm (fun x => G x 0) p volume +
        eLpNorm (fun x => G x 1) p volume := by
      rw [eLpNorm_norm, eLpNorm_norm]

theorem halfPlane_subcritical_eLpNorm_le
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) f UpperHalfPlane)
    (hf : HasCompactSupport f) :
    eLpNorm f (ENNReal.ofReal (2 * p / (2 - p)))
        (volume.restrict UpperHalfPlane) ≤
      ENNReal.ofReal (DeGiorgi.CGns 2 p) *
        (2 * (eLpNorm (fun x => w.weakGrad x 0) (ENNReal.ofReal p)
          (volume.restrict UpperHalfPlane) +
          eLpNorm (fun x => w.weakGrad x 1) (ENNReal.ofReal p)
          (volume.restrict UpperHalfPlane))) := by
  have hp' : 1 ≤ ENNReal.ofReal p := by
    exact_mod_cast (ENNReal.ofReal_le_ofReal hp.le)
  let W := evenReflectionWitness hp' w
  have hu : AEStronglyMeasurable (evenExtension f) volume := by
    simpa only [Measure.restrict_univ] using W.memLp.aestronglyMeasurable
  have hG : ∀ i : Fin 2, MemLp (fun x => W.weakGrad x i)
      (ENNReal.ofReal p) volume := by
    intro i
    simpa only [Measure.restrict_univ] using W.weakGrad_component_memLp i
  obtain ⟨φ, hφs, hφc, _, hφf, hφg⟩ :=
    DeGiorgi.exists_smooth_compactSupport_W1p_approx_univ hp W
      (evenExtension_hasCompactSupport hf)
  have hglobal :
      eLpNorm (evenExtension f) (ENNReal.ofReal (2 * p / (2 - p))) volume ≤
        ENNReal.ofReal (DeGiorgi.CGns 2 p) *
          eLpNorm (fun x => ‖W.weakGrad x‖) (ENNReal.ofReal p) volume := by
    simpa using
      (DeGiorgi.sobolev_of_approx (d := 2) hp.le hp₂ hu
        (fun i => (hG i).aestronglyMeasurable)
        φ hφs hφc hφf hφg)
  have hgrad :
      eLpNorm (fun x => ‖W.weakGrad x‖) (ENNReal.ofReal p) volume ≤
        2 * (eLpNorm (fun x => w.weakGrad x 0) (ENNReal.ofReal p)
          (volume.restrict UpperHalfPlane) +
          eLpNorm (fun x => w.weakGrad x 1) (ENNReal.ofReal p)
          (volume.restrict UpperHalfPlane)) := by
    calc
      _ ≤ eLpNorm (fun x => W.weakGrad x 0) (ENNReal.ofReal p) volume +
          eLpNorm (fun x => W.weakGrad x 1) (ENNReal.ofReal p) volume :=
        gradient_eLpNorm_le_coordinate_sum hp' hG
      _ ≤ 2 * eLpNorm (fun x => w.weakGrad x 0) (ENNReal.ofReal p)
          (volume.restrict UpperHalfPlane) +
          2 * eLpNorm (fun x => w.weakGrad x 1) (ENNReal.ofReal p)
          (volume.restrict UpperHalfPlane) :=
        add_le_add ((evenReflectionWitness_eLpNorm_bounds hp' w).2 0)
          ((evenReflectionWitness_eLpNorm_bounds hp' w).2 1)
      _ = _ := by rw [mul_add]
  have heq : evenExtension f =ᵐ[volume.restrict UpperHalfPlane] f := by
    filter_upwards [ae_restrict_mem upperHalfPlane_measurable] with x hx
    exact evenExtension_eqOn_upper f hx
  calc
    _ = eLpNorm (evenExtension f) (ENNReal.ofReal (2 * p / (2 - p)))
        (volume.restrict UpperHalfPlane) :=
      (eLpNorm_congr_ae heq).symm
    _ ≤ eLpNorm (evenExtension f) (ENNReal.ofReal (2 * p / (2 - p)))
        volume :=
      eLpNorm_mono_measure (evenExtension f) Measure.restrict_le_self
    _ ≤ _ := by
      apply hglobal.trans
      gcongr

theorem halfPlane_subcritical_memLp
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    {f : E → ℝ}
    (w : DeGiorgi.MemW1pWitness (ENNReal.ofReal p) f UpperHalfPlane)
    (hf : HasCompactSupport f) :
    MemLp f (ENNReal.ofReal (2 * p / (2 - p)))
      (volume.restrict UpperHalfPlane) := by
  refine ⟨w.memLp.aestronglyMeasurable, ?_⟩
  apply lt_of_le_of_lt (halfPlane_subcritical_eLpNorm_le hp hp₂ w hf)
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  apply ENNReal.mul_lt_top (by norm_num)
  exact ENNReal.add_lt_top.mpr
    ⟨(w.weakGrad_component_memLp 0).eLpNorm_lt_top,
      (w.weakGrad_component_memLp 1).eLpNorm_lt_top⟩

end RadialPower.ProjectionBoundaryRegularity
