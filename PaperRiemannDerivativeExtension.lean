import PaperHolomorphicClosedC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric Complex
open scoped Topology ContDiff
namespace PlanarArxiv.Conformal
private abbrev J := RadialPower.ProjectedLinear.complexPlaneIsometry
local notation "E" => PlanarPDE.Plane

namespace ClosedRiemannMap
variable {Ω : Set ℂ} (R : ClosedRiemannMap Ω)

theorem forward_analyticAt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ R.forward z := by
  apply (R.holomorphic.analyticAt (isOpen_ball.mem_nhds hz)).congr
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact R.forward_eq hw

theorem inverse_derivative_product {x : ℂ} (hx : x ∈ Ω) :
    deriv R.forward (R.inverse x) * deriv R.inverse x = 1 := by
  have hc := (R.forward_analyticAt (R.inverse_mem_disk hx)).differentiableAt.hasDerivAt.comp x
    (R.inverse_analyticAt hx).differentiableAt.hasDerivAt
  have he : R.forward ∘ R.inverse =ᶠ[𝓝 x] (id : ℂ → ℂ) := by
    filter_upwards [R.isOpen_region.mem_nhds hx] with y hy
    exact R.right_inverse y (subset_closure hy)
  simpa only [he.deriv_eq,deriv_id] using hc.deriv.symm

theorem inverse_derivative_lower {x : ℂ} (hx : x ∈ Ω) :
    1 ≤ (R.Lip : ℝ) * ‖deriv R.inverse x‖ := by
  have he := congrArg norm (R.inverse_derivative_product hx)
  rw [norm_mul,norm_one] at he
  calc
    1 = ‖deriv R.forward (R.inverse x)‖ * ‖deriv R.inverse x‖ := he.symm
    _ ≤ (R.Lip : ℝ) * ‖deriv R.inverse x‖ :=
      mul_le_mul_of_nonneg_right (norm_deriv_le_of_lipschitz R.lipschitz) (norm_nonneg _)

end ClosedRiemannMap

/-- Recover a continuous, nowhere-zero extension of the actual inverse
complex derivative from the proved C1 logarithmic modulus near the boundary. -/
theorem original_inverse_derivative_extension (D : PlanarPDE.Domain)
    (hg : ∀ x ∈ frontier D.region,
      PlanarPDE.NormalizedBoundary.C2GraphBoundaryAt D.region x)
    (R : ClosedRiemannMap (Perron.domain D hg).region) :
    ∃ k : ℂ → ℂ, ContinuousOn k (closure (Perron.domain D hg).region) ∧
      (∀ x ∈ (Perron.domain D hg).region, k x=deriv R.inverse x) ∧
      (∀ x ∈ closure (Perron.domain D hg).region, k x≠0) := by
  classical
  let Ω := (Perron.domain D hg).region
  obtain ⟨h,K,hK,hKD,hc,_hz,heq,hneg⟩ := original_inverse_log_cutoff D hg R
  have hcl : closure Ω=J ⁻¹' closure D.region := by
    change closure (J.toHomeomorph ⁻¹' D.region)=J.toHomeomorph ⁻¹' closure D.region
    exact (J.toHomeomorph.preimage_closure D.region).symm
  have hu : UniqueDiffOn ℝ (closure Ω) := by
    rw [hcl]
    exact J.toContinuousLinearEquiv.uniqueDiffOn_preimage_iff.mpr
      (BoundaryGeometry.finite_C2_uniqueDiffOn_closure D.isOpen hg)
  let v : ℂ → ℝ := h ∘ J
  have hv : ContDiffOn ℝ 1 v (closure Ω) :=
    hc.comp J.toContinuousLinearEquiv.contDiff.contDiffOn (fun x hx => by simpa only [hcl,mem_preimage] using hx)
  let A : ℂ → ℂ := fun x => R.inverse x *
    ((fderivWithin ℝ v (closure Ω) x 1 : ℂ) -
      Complex.I * (fderivWithin ℝ v (closure Ω) x Complex.I : ℂ))
  have hAc : ContinuousOn A (closure Ω) := by
    have hd := hv.continuousOn_fderivWithin hu (by norm_num)
    exact R.inverse_lipschitz.continuous.continuousOn.mul
      ((Complex.continuous_ofReal.comp_continuousOn (hd.clm_apply continuousOn_const)).sub
        (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn (hd.clm_apply continuousOn_const))))
  have hAeq (x : ℂ) (hx : x ∈ Ω) (hxK : J x ∉ K) : A x=deriv R.inverse x := by
    have hlog : v =ᶠ[𝓝 x] (fun y => Real.log ‖R.inverse y‖) := by
      have hh := J.continuous.continuousAt.tendsto.eventually (heq (J x) hxK)
      filter_upwards [hh] with y hy
      simpa only [v,Function.comp_apply,J.symm_apply_apply] using hy
    have hn : R.inverse x≠0 := by
      intro hn
      have hlt := hneg (J x) hx hxK
      have hzero := (heq (J x) hxK).self_of_nhds
      simp only [J.symm_apply_apply,hn,norm_zero,Real.log_zero] at hzero
      linarith
    dsimp only [A]
    rw [fderivWithin_of_mem_nhds (mem_of_superset (R.isOpen_region.mem_nhds hx) subset_closure),
      hlog.fderiv_eq]
    exact (derivative_from_log_norm (R.inverse_analyticAt hx).differentiableAt.hasDerivAt hn).symm
  let k : ℂ → ℂ := fun x => if x∈Ω then deriv R.inverse x else A x
  have hki (x : ℂ) (hx : x∈Ω) : k x=deriv R.inverse x := if_pos hx
  have hkc : ContinuousOn k (closure Ω) := by
    intro x hx
    by_cases hxi : x∈Ω
    · have he : k =ᶠ[𝓝 x] deriv R.inverse := by
        filter_upwards [R.isOpen_region.mem_nhds hxi] with y hy
        exact hki y hy
      exact ((R.inverse_analyticAt hxi).deriv.continuousAt.congr_of_eventuallyEq he).continuousWithinAt
    · have hxK : J x∉K := fun hh => hxi (hKD hh)
      have hnear : ∀ᶠ y in 𝓝 x, J y∉K :=
        J.continuous.continuousAt.tendsto.eventually (hK.isClosed.isOpen_compl.mem_nhds hxK)
      have he : k =ᶠ[𝓝[closure Ω] x] A := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds hnear] with y hy
        by_cases hyi : y∈Ω
        · exact (hki y hyi).trans (hAeq y hyi hy).symm
        · exact if_neg hyi
      exact (hAc x hx).congr_of_eventuallyEq he (if_neg hxi)
  refine ⟨k,hkc,hki,?_⟩
  intro x hx hzero
  have : NeBot (𝓝[Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ht : Tendsto (fun y => (R.Lip : ℝ)*‖k y‖) (𝓝[Ω] x) (𝓝 ((R.Lip : ℝ)*‖k x‖)) :=
    ((hkc x hx).mono subset_closure).norm.const_mul _
  have hh : 1 ≤ (R.Lip : ℝ)*‖k x‖ := ge_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hki y hy]
    exact R.inverse_derivative_lower hy)
  simp only [hzero,norm_zero,mul_zero] at hh
  norm_num at hh

end PlanarArxiv.Conformal
