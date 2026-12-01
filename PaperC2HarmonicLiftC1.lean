import PaperPerron
import PaperC2ClosedRegularity
import DifferentialGeometry.Analysis.Elliptic.Euclidean.MaximumPrinciple

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open DifferentialGeometry.Analysis
open RadialPower.ProjectionWeak
open scoped Topology ContDiff ENNReal

namespace PlanarArxiv.BoundaryRegularity

local notation "E" => PlanarPDE.Plane
local notation "Δ" => Laplacian.laplacian

private theorem laplacian_add_at {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Δ (u + v) x = Δ u x + Δ v x := hu.laplacian_add hv

private theorem laplacian_sub_at {u v : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Δ (u - v) x = Δ u x - Δ v x := hu.laplacian_sub hv

private theorem continuous_laplacian {u : E → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (Δ u) := continuous_iff_continuousAt.mpr
      (fun _ => hu.contDiffAt.continuousAt_laplacian)

/-- A strictly superharmonic classical function with zero continuous trace
is positive at each interior point. -/
theorem strict_superharmonic_positive (D : PlanarPDE.Domain) {u : E → ℝ}
    (hc : ContinuousOn u (closure D.region))
    (hz : EqOn u 0 (frontier D.region))
    (hu : ∀ x ∈ D.region, ContDiffAt ℝ 2 u x)
    (hΔ : ∀ x ∈ D.region, Δ u x < 0) :
    ∀ x ∈ D.region, 0 < u x := by
  have hn : ∀ x ∈ closure D.region, (-u) x ≤ (0 : ℝ) := by
    apply le_of_laplacian_pos_of_le_frontier D.compact hc.neg.upperSemicontinuousOn
    · intro x hx
      rw [D.isOpen.interior_eq] at hx
      exact (hu x hx).neg
    · intro x hx
      rw [D.isOpen.interior_eq] at hx
      simpa only [laplacian_neg, Pi.neg_apply, neg_pos] using hΔ x hx
    · intro x hx
      change -u x ≤ 0
      have he : u x = 0 := hz hx
      rw [he, neg_zero]
  have hnonneg : ∀ x ∈ D.region, 0 ≤ u x :=
    fun x hx => neg_nonpos.mp (hn x (subset_closure hx))
  intro x hx
  apply lt_of_le_of_ne (hnonneg x hx)
  intro he
  have hm : IsLocalMin u x := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact he.symm.le.trans (hnonneg y hy)
  exact (not_lt_of_ge (laplacian_nonneg_of_localMin (hu x hx) hm)) (hΔ x hx)

private def quadratic (a : ℝ) (x : E) : ℝ := a*‖x‖^2

private theorem quadratic_smooth (a : ℝ) : ContDiff ℝ 2 (quadratic a) :=
  contDiff_const.mul (contDiff_id.norm_sq ℝ)

private theorem quadratic_laplacian (a : ℝ) (x : E) :
    Δ (quadratic a) x = 4*a := by
  have he : Δ (quadratic a) x = a*Δ (fun z : E => ‖z‖^2) x :=
    laplacian_smul a (contDiffAt_id.norm_sq ℝ)
  rw [he,InnerProductSpace.laplacian_norm_sq]
  norm_num [finrank_euclideanSpace]
  ring

/-- The Perron construction gives positive zero-trace torsion with constant
source `4 * M`. The case `M = 1` gives source `4`. -/
theorem perron_torsion (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (M : ℝ) (hM : 0 < M) :
    ∃ Q : E → ℝ, ContinuousOn Q (closure D.region) ∧
      EqOn Q 0 (frontier D.region) ∧
      (∀ x ∈ D.region, ContDiffAt ℝ 2 Q x) ∧
      (∀ x ∈ D.region, -Δ Q x = 4 * M) ∧
      (∀ x ∈ D.region, 0 < Q x) ∧
      IsH01Poisson D.region (fun _ => 4 * M) Q := by
  let b := quadratic (-M)
  have hb : ContDiff ℝ 2 b := quadratic_smooth _
  obtain ⟨h, hc, ht, hh⟩ :=
    Perron.harmonic_extension D hg hb.continuous.continuousOn
  let Q := b - h
  have hQc : ContinuousOn Q (closure D.region) := hb.continuous.continuousOn.sub hc
  have hQt : EqOn Q 0 (frontier D.region) := by
    intro x hx
    change b x - h x = 0
    rw [ht hx, sub_self]
  have hQi (x : E) (hx : x ∈ D.region) : ContDiffAt ℝ 2 Q x :=
    hb.contDiffAt.sub (hh x hx).1
  have hQΔ (x : E) (hx : x ∈ D.region) : -Δ Q x = 4 * M := by
    change -Δ (b - h) x = _
    rw [laplacian_sub_at hb.contDiffAt (hh x hx).1, (hh x hx).2]
    change -(Δ (quadratic (-M)) x - 0) = _
    rw [quadratic_laplacian]
    ring
  have hp := strict_superharmonic_positive D hQc hQt hQi
    (fun x hx => by linarith [hQΔ x hx])
  exact ⟨Q, hQc, hQt, hQi, hQΔ, hp,
    ClassicalH01.positive_C2_isH01Poisson D
      (fun x hx => (hQi x hx).contDiffWithinAt) hQc hQt hp continuousOn_const
      (fun _ _ => by positivity) hQΔ⟩

/-- Signed classical zero-trace solutions have finite energy and satisfy the
weak equation. Positive torsion shifts supply the finite energy. -/
theorem signed_C2_isH01Poisson (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {u f : E → ℝ}
    (hc : ContinuousOn u (closure D.region))
    (hz : EqOn u 0 (frontier D.region))
    (hi : ∀ x ∈ D.region, ContDiffAt ℝ 2 u x)
    (hf : ContinuousOn f (closure D.region))
    (hΔ : ∀ x ∈ D.region, -Δ u x = f x) :
    IsH01Poisson D.region f u := by
  obtain ⟨C, hC⟩ := D.compact.exists_bound_of_continuousOn hf
  let M : ℝ := |C| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨Q, hQc, hQz, hQi, hQΔ, hQp, hQw⟩ := perron_torsion D hg M hM
  let v := u + Q
  let F : E → ℝ := fun x => f x + 4 * M
  have hvc : ContinuousOn v (closure D.region) := hc.add hQc
  have hvz : EqOn v 0 (frontier D.region) := by
    intro x hx
    change u x + Q x = 0
    have hu0 : u x = 0 := hz hx
    have hQ0 : Q x = 0 := hQz hx
    rw [hu0, hQ0, add_zero]
  have hvi (x : E) (hx : x ∈ D.region) : ContDiffAt ℝ 2 v x :=
    (hi x hx).add (hQi x hx)
  have hFc : ContinuousOn F (closure D.region) := hf.add continuousOn_const
  have hFp (x : E) (hx : x ∈ D.region) : 0 < F x := by
    have hbound := hC x (subset_closure hx)
    rw [Real.norm_eq_abs] at hbound
    dsimp [F, M]
    linarith [neg_abs_le (f x), le_abs_self C, abs_nonneg C]
  have hvΔ (x : E) (hx : x ∈ D.region) : -Δ v x = F x := by
    change -Δ (u + Q) x = _
    rw [laplacian_add_at (hi x hx) (hQi x hx)]
    dsimp [F]
    linarith [hΔ x hx, hQΔ x hx]
  have hvp := strict_superharmonic_positive D hvc hvz hvi
    (fun x hx => by linarith [hvΔ x hx, hFp x hx])
  have hv2 : ContDiffOn ℝ 2 v D.region := fun x hx => (hvi x hx).contDiffWithinAt
  have hQ2 : ContDiffOn ℝ 2 Q D.region := fun x hx => (hQi x hx).contDiffWithinAt
  have hvw := ClassicalH01.positive_C2_isH01Poisson D hv2 hvc hvz hvp hFc
    (fun x hx => (hFp x hx).le) hvΔ
  have hu_eq : v - Q = u := by
    funext x
    change u x + Q x - Q x = u x
    ring
  have huw : DeGiorgi.MemH01 u D.region := by
    rw [← hu_eq]
    exact DeGiorgi.MemW01p.sub hvw.1 hQw.1
  have hvgrad := LevelTest.grad_L2 D hv2 hvc hvz hvp hFc
    (fun x hx => (hFp x hx).le) hvΔ
  have hQgrad := LevelTest.grad_L2 D hQ2 hQc hQz hQp
    (continuousOn_const : ContinuousOn (fun _ : E => 4 * M) (closure D.region))
    (fun _ _ => by positivity) hQΔ
  have hugrad : MemLp (DeGiorgi.smoothGradField u) 2 (volume.restrict D.region) := by
    apply (memLp_congr_ae ?_).mp (hvgrad.sub hQgrad)
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    have hdv := ((hvi x hx).differentiableAt (by norm_num)).hasFDerivAt
    have hdQ := ((hQi x hx).differentiableAt (by norm_num)).hasFDerivAt
    have hd : fderiv ℝ u x = fderiv ℝ v x - fderiv ℝ Q x := by
      rw [← hu_eq]
      exact (hdv.sub hdQ).fderiv
    ext i
    simp [DeGiorgi.smoothGradField, hd]
  have hu2 : ContDiffOn ℝ 2 u D.region := fun x hx => (hi x hx).contDiffWithinAt
  let w := ClassicalH01.classicalWitness D
    (hu2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)) hc hugrad
  apply isH01Poisson_of_compact_tests D.isOpen
    (ClassicalH01.continuous_closed_memLp_two D hf) huw
  intro hw φ hφ
  have hcomp (i : Fin 2) :
      (fun x => hw.weakGrad x i) =ᵐ[volume.restrict D.region]
        (fun x => w.weakGrad x i) :=
    (hw.isWeakGrad i).ae_eq D.isOpen (w.isWeakGrad i)
      ((hw.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
      ((w.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  have he : hw.weakGrad =ᵐ[volume.restrict D.region] DeGiorgi.smoothGradField u := by
    filter_upwards [ae_all_iff.mpr hcomp] with x hx
    ext i
    exact hx i
  have ht := LevelTest.compact_green hu2
    (hφ.1.of_le (by exact WithTop.coe_le_coe.mpr le_top)) hφ.2.1 hφ.2.2
  calc
    _ = ∫ x in D.region, ⟪DeGiorgi.smoothGradField u x, DeGiorgi.smoothGradField φ x⟫_ℝ :=
      integral_congr_ae (he.mono fun x hx => by rw [hx])
    _ = ∫ x in D.region, (-Δ u x) * φ x := ht.2
    _ = _ := setIntegral_congr_fun D.isOpen.measurableSet (fun x hx => by rw [hΔ x hx])

/-- Qualitative closed `C¹` regularity of the actual Perron lift of global
`C²` data on the original domain, with its zero-trace `H¹₀` projection. -/
theorem perron_harmonic_lift_closed_C1 (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    {g : E → ℝ} (hg2 : ContDiff ℝ 2 g) :
    ∃ h : E → ℝ,
      h = PDELibNextR7.MovingProjection.lift (Perron.domain D hg)
          (g ∘ RadialPower.ProjectedLinear.complexPlaneIsometry) ∘ RadialPower.ProjectedLinear.complexPlaneIsometry.symm ∧
      EqOn h g (frontier D.region) ∧
      (∀ x ∈ D.region, ContDiffAt ℝ 2 h x ∧ Δ h x = 0) ∧
      ContDiffOn ℝ 1 h (closure D.region) ∧
      IsH01Poisson D.region (fun x => -Δ g x) (g - h) := by
  let J := RadialPower.ProjectedLinear.complexPlaneIsometry
  let A := Perron.domain D hg
  let H := PDELibNextR7.MovingProjection.lift A (g ∘ J)
  let h : E → ℝ := H ∘ J.symm
  have hfront : frontier A.region = J ⁻¹' frontier D.region :=
    (J.toHomeomorph.preimage_frontier D.region).symm
  have hcl : closure A.region = J ⁻¹' closure D.region :=
    (J.toHomeomorph.preimage_closure D.region).symm
  have hH := PDELibNextR7.MovingProjection.lift_spec A
    (hg2.continuous.comp J.continuous).continuousOn
  have hhc : ContinuousOn h (closure D.region) := by
    apply hH.1.2.comp J.symm.continuous.continuousOn
    intro x hx
    rw [hcl]
    change J (J.symm x) ∈ closure D.region
    rwa [J.apply_symm_apply]
  have hht : EqOn h g (frontier D.region) := by
    intro x hx
    have hm : J.symm x ∈ frontier A.region := by
      rw [hfront]
      change J (J.symm x) ∈ frontier D.region
      rwa [J.apply_symm_apply]
    simpa only [h, H, Function.comp_apply, J.apply_symm_apply] using hH.2 hm
  have hhi (x : E) (hx : x ∈ D.region) : ContDiffAt ℝ 2 h x ∧ Δ h x = 0 := by
    have hm : J.symm x ∈ A.region := by
      change J (J.symm x) ∈ D.region
      rwa [J.apply_symm_apply]
    have hreg := hH.1.1 _ hm
    exact ⟨hreg.1.comp x J.symm.toContinuousLinearEquiv.contDiff.contDiffAt,
      (J.symm.laplacian_comp H x).trans hreg.2.self_of_nhds⟩
  have hPc : ContinuousOn (g - h) (closure D.region) :=
    hg2.continuous.continuousOn.sub hhc
  have hPt : EqOn (g - h) 0 (frontier D.region) := by
    intro x hx
    change g x - h x = 0
    rw [hht hx, sub_self]
  have hPi (x : E) (hx : x ∈ D.region) : ContDiffAt ℝ 2 (g - h) x :=
    hg2.contDiffAt.sub (hhi x hx).1
  have hf : ContinuousOn (fun x => -Δ g x) (closure D.region) :=
    (continuous_laplacian hg2).neg.continuousOn
  have hw : IsH01Poisson D.region (fun x => -Δ g x) (g - h) := by
    apply signed_C2_isH01Poisson D hg hPc hPt hPi hf
    intro x hx
    rw [laplacian_sub_at hg2.contDiffAt (hhi x hx).1, (hhi x hx).2, sub_zero]
  have hP1 := rough_poisson_closed_C1 D.isOpen hg
    (ClassicalH01.continuous_closed_memLp D hf 2)
    (ClassicalH01.continuous_closed_memLp D hf 4) hw hPc hPi
  have h1 : ContDiffOn ℝ 1 h (closure D.region) := by
    have he : g - (g - h) = h := by
      funext x
      change g x - (g x - h x) = h x
      ring
    rw [← he]
    exact ((hg2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffOn).sub hP1
  exact ⟨h, rfl, hht, hhi, h1, hw⟩

end PlanarArxiv.BoundaryRegularity
