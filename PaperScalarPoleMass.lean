import PaperPerronPoleExpansion
import AllPathSourceRobinTranslatedPoleFlux
import PaperAtomicCircleBounds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open RadialPower.ReducedEquations RadialPower.ReversePohozaev RadialPower.ProjectedLinear
open scoped Topology ContDiff
namespace PlanarArxiv.Concentration
local notation "E" => PlanarPDE.Plane

def scalarCircleFlux (a : E) (r : ℝ) (u v : E → ℝ) : ℝ :=
  ∫ θ in -Real.pi..Real.pi, r^2*
    (circleNormalDerivative u (physicalCircle a r θ) θ*
      circleNormalDerivative v (physicalCircle a r θ) θ-
     circleTangentDerivative u (physicalCircle a r θ) θ*
      circleTangentDerivative v (physicalCircle a r θ) θ)

/-- The actual logarithmic singularities determine the shrinking-circle
radial flux. The regular parts need only be C1 near the pole. -/
theorem log_pole_scalar_flux_tendsto {a : E} {R cu cv : ℝ} (hR : 0 < R)
    {H J : E → ℝ} (hH : ContDiffOn ℝ 1 H (ball a (2*R)))
    (hJ : ContDiffOn ℝ 1 J (ball a (2*R))) :
    Tendsto (fun r => scalarCircleFlux a r (logPolePotential a cu H) (logPolePotential a cv J))
      (𝓝[>] 0) (𝓝 (cu*cv/(2*Real.pi))) := by
  have hπ : 2*Real.pi ≠ 0 := by positivity
  obtain ⟨K,hK,herr⟩ := PlanarPDE.AllPathSourceRobin.actual_log_pole_flux_error
    (a:=cu/(2*Real.pi)) (b:=cv/(2*Real.pi)) hR hH hJ
  simp only [mul_div_cancel₀ _ hπ] at herr
  have ht : Tendsto (fun r : ℝ => 2*Real.pi*
      (r*(|cu/(2*Real.pi)|+|cv/(2*Real.pi)|)*K+2*r^2*K^2))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left inf_le_left
    simpa only [zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] using
      ((h0.mul_const (|cu/(2*Real.pi)|+|cv/(2*Real.pi)|)).mul_const K |>.add
        ((h0.pow 2).const_mul 2 |>.mul_const (K^2))).const_mul (2*Real.pi)
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR),ht.eventually (gt_mem_nhds hε)] with r hr hrR he
  have hb := herr r hr hrR.le
  exact (by simpa only [scalarCircleFlux,Real.dist_eq,mul_div_assoc] using hb.trans_lt he)

theorem log_pole_mass_product {a : E} {R cu cv θ : ℝ} (hR : 0 < R)
    {H J : E → ℝ} (hH : ContDiffOn ℝ 1 H (ball a (2*R)))
    (hJ : ContDiffOn ℝ 1 J (ball a (2*R)))
    (hflux : ∀ r, 0 < r → r ≤ R →
      scalarCircleFlux a r (logPolePotential a cu H) (logPolePotential a cv J)=4*θ) :
    cu*cv=8*Real.pi*θ := by
  have he : (fun r => scalarCircleFlux a r (logPolePotential a cu H) (logPolePotential a cv J))
      =ᶠ[𝓝[>] 0] (fun _ => 4*θ) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
    exact hflux r hr hrR.le
  have h := tendsto_nhds_unique ((log_pole_scalar_flux_tendsto hR hH hJ).congr' he) tendsto_const_nhds
  have hπ : 0 < 2*Real.pi := by positivity
  have hh := (div_eq_iff hπ.ne').mp h
  nlinarith

theorem finite_green_eq_logPolePotential {ι : Type*} [DecidableEq ι] (D : Domain)
    (hg : ∀ x ∈ frontier D.region, NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c : ι → ℝ) {i : ι} (hi : i ∈ F) :
    (fun x => ∑ j ∈ F, c j*Perron.green D hg x (a j))=
      logPolePotential (a i) (c i) (Perron.poleRegular D hg F a c i) := by
  funext x
  exact Perron.finite_green_pole_decomposition D hg F a c hi x

/-- The radial Pohozaev value on every sufficiently small physical circle
forces the product of the two actual Green coefficients. -/
theorem finite_green_mass_product_of_local_flux {ι : Type*} [DecidableEq ι]
    (D : Domain)
    (hg : ∀ x ∈ frontier D.region, NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (F : Finset ι) (a : ι → E) (c d : ι → ℝ) {i : ι} (hi : i ∈ F)
    (hFD : ∀ j ∈ F, a j ∈ D.region)
    (hsep : ∀ j ∈ F.erase i, a i ≠ a j) {θ : ℝ}
    (hflux : ∀ r, 0 < r → closedBall (a i) r ⊆ D.region →
      (∀ j ∈ F.erase i, r < dist (a j) (a i)) →
      scalarCircleFlux (a i) r (fun x => ∑ j ∈ F, c j*Perron.green D hg x (a j))
        (fun x => ∑ j ∈ F, d j*Perron.green D hg x (a j))=4*θ) :
    c i*d i=8*Real.pi*θ := by
  obtain ⟨R,hR,hball,hdis⟩ := finite_interior_isolating_radius D.isOpen (F.image a) (hFD i hi)
  have hs (j : ι) (hj : j ∈ F.erase i) : R < dist (a j) (a i) :=
    hdis (a j) (Finset.mem_image.mpr ⟨j,Finset.mem_of_mem_erase hj,rfl⟩) (hsep j hj).symm
  have hreg (b : ι → ℝ) : ContDiffOn ℝ 1 (Perron.poleRegular D hg F a b i)
      (ball (a i) (2*(R/2))) := by
    intro x hx
    have hxR : x ∈ closedBall (a i) R := by
      apply ball_subset_closedBall
      simpa only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hx
    have hh := Perron.poleRegular_harmonic_field D hg F a b hi hFD (hball hxR) (by
      intro j hj he
      subst x
      exact (not_le_of_gt (hs j hj)) hxR)
    exact (hh.1.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffWithinAt
  apply log_pole_mass_product (half_pos hR) (hreg c) (hreg d)
  intro r hr hrR
  have hle : r ≤ R := hrR.trans (half_le_self hR.le)
  have hf := hflux r hr (fun x hx => hball (closedBall_subset_closedBall hle hx))
    (fun j hj => hle.trans_lt (hs j hj))
  rwa [finite_green_eq_logPolePotential D hg F a c hi,
    finite_green_eq_logPolePotential D hg F a d hi] at hf

end PlanarArxiv.Concentration
