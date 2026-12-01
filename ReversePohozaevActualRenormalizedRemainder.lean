import ReversePohozaevNewtonTransport
import ReversePohozaevRenormalizedSplit
import ReversePohozaevRenormalizedRemainderWeight
import ReversePohozaevHarmonicWeightedRigidity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReversePohozaev
open SignedGreen DifferentialGeometry.Analysis
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal renormalized potential in the original physical plane. -/
def planarRenormalizedPotential (f : E → ℝ) (x : E) : ℝ :=
  -(2*Real.pi)⁻¹*∫ y,f y*(Real.log ‖x-y‖-Real.log (1+‖y‖))

theorem planarRenormalizedPotential_eq_complex (f : E → ℝ) (x : E) :
    planarRenormalizedPotential f x =
      renormalizedLogPotential (fun z => f (planeComplex.symm z)) (planeComplex x) := by
  have hm : MeasurePreserving planeComplex volume volume :=
    Complex.orthonormalBasisOneI.measurePreserving_repr_symm
  have he := hm.integral_comp planeComplex.toHomeomorph.measurableEmbedding
    (fun z => f (planeComplex.symm z)*
      (Real.log ‖planeComplex x-z‖-Real.log (1+‖z‖)))
  have hnorm (y : E) : ‖planeComplex x-planeComplex y‖=‖x-y‖ := by
    rw [←map_sub,planeComplex.norm_map]
  simp only [LinearIsometryEquiv.symm_apply_apply,hnorm,planeComplex.norm_map] at he
  exact congrArg (fun a : ℝ => -(2*Real.pi)⁻¹*a) he

/-- Local Newton harmonicity and the actual harmonic far tail combine to
give whole-plane harmonicity of the same, literal renormalized remainder. -/
theorem actual_complex_renormalized_remainder_harmonic {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hP : ∀ x,-Laplacian.laplacian u x=f x) :
    HarmonicOnNhd (fun z => u (planeComplex.symm z)-
      renormalizedLogPotential (fun w => f (planeComplex.symm w)) z) univ := by
  let fc : ℂ → ℝ := fun z => f (planeComplex.symm z)
  have hfc : Continuous fc := hf.comp planeComplex.symm.continuous
  have hfi : Integrable fc := planeComplex.symm.measurePreserving.integrable_comp_of_integrable hi
  intro z _hz
  let R := ‖z‖+1
  have hR : 0<R := by dsimp [R]; positivity
  have hzR : z ∈ ball (0:ℂ) R := by simp only [mem_ball,dist_zero_right]; dsimp [R]; linarith
  have hz2R : z ∈ ball (0:ℂ) (2*R) := by
    simp only [mem_ball,dist_zero_right] at hzR ⊢
    linarith
  have hlocal := complex_local_newton_remainder hu hf hP (by positivity : 0<2*R) z hz2R
  have htail := harmonicOnNhd_renormalized_log_tail hR hfc hfi z hzR
  let c : ℝ := (2*Real.pi)⁻¹*(∫ y in ball (0:ℂ) (2*R),fc y*Real.log (1+‖y‖))
  have hcomb : HarmonicAt (fun w =>
      (u (planeComplex.symm w)-logarithmicPotential ((ball (0:ℂ) (2*R)).indicator fc) w)-c+
        (2*Real.pi)⁻¹*renormalizedLogTail fc R w) z := by
    convert! (hlocal.sub (harmonicAt_const c)).add
      (htail.const_smul (c := (2*Real.pi)⁻¹)) using 1
  have he : (fun w => u (planeComplex.symm w)-renormalizedLogPotential fc w) =
      (fun w => (u (planeComplex.symm w)-
        logarithmicPotential ((ball (0:ℂ) (2*R)).indicator fc) w)-c+
        (2*Real.pi)⁻¹*renormalizedLogTail fc R w) := by
    funext w
    rw [renormalizedLogPotential_eq_local_add_reference_sub_tail hfc hfi hR]
    dsimp [c]
    ring
  rw [he]
  exact hcomb

theorem actual_planar_renormalized_remainder_harmonic {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hP : ∀ x,-Laplacian.laplacian u x=f x) :
    HarmonicOnNhd (fun x => u x-planarRenormalizedPotential f x) univ := by
  have hh := actual_complex_renormalized_remainder_harmonic hu hf hi hP
  let H : ℂ → ℝ := fun z => u (planeComplex.symm z)-
    renormalizedLogPotential (fun w => f (planeComplex.symm w)) z
  have he : (fun x => u x-planarRenormalizedPotential f x) = H ∘ planeComplex := by
    funext x
    simp only [H,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply,
      planarRenormalizedPotential_eq_complex]
  rw [he]
  intro x _hx
  have h := hh (planeComplex x) (mem_univ _)
  refine ⟨h.1.comp x planeComplex.toContinuousLinearEquiv.contDiff.contDiffAt,?_⟩
  filter_upwards [h.2.comp_tendsto planeComplex.continuous.continuousAt] with y hy
  change Laplacian.laplacian (H ∘ planeComplex) y=0
  rw [planeComplex.laplacian_comp]
  exact hy

/-- Finite exponential mass forces the actual harmonic remainder to be a
constant. No symmetry, logarithmic moment, or harmonicity is assumed. -/
theorem actual_poisson_constant_representation {u f : E → ℝ}
    (hu : ContDiff ℝ 2 u) (hf : Continuous f) (hi : Integrable f)
    (hn : ∀ x,0≤f x) (hP : ∀ x,-Laplacian.laplacian u x=f x)
    (hei : Integrable (fun x => Real.exp (u x))) :
    ∃ c : ℝ, ∀ x,u x=c+planarRenormalizedPotential f x := by
  let fc : ℂ → ℝ := fun z => f (planeComplex.symm z)
  let uc : ℂ → ℝ := fun z => u (planeComplex.symm z)
  have hfc : Continuous fc := hf.comp planeComplex.symm.continuous
  have hfi : Integrable fc := planeComplex.symm.measurePreserving.integrable_comp_of_integrable hi
  have heiC : Integrable (fun z => Real.exp (uc z)) :=
    planeComplex.symm.measurePreserving.integrable_comp_of_integrable hei
  have hweight := renormalized_remainder_weight_integrable hfc hfi
    (fun z => hn _) (hu.continuous.comp planeComplex.symm.continuous).measurable heiC
  have hh := actual_complex_renormalized_remainder_harmonic hu hf hi hP
  have hm : 0≤(∫ y,fc y)/(2*Real.pi) :=
    div_nonneg (integral_nonneg fun y => hn _) (by positivity)
  have hc := harmonic_constant_of_integrable_weight
    (fun z => uc z-renormalizedLogPotential fc z) hh _ hm hweight
  refine ⟨uc 0-renormalizedLogPotential fc 0,?_⟩
  intro x
  have he := hc (planeComplex x) 0
  simp only [uc,LinearIsometryEquiv.symm_apply_apply] at he
  rw [planarRenormalizedPotential_eq_complex]
  change u x=(uc 0-renormalizedLogPotential fc 0)+renormalizedLogPotential fc (planeComplex x)
  linarith

end RadialPower.ReversePohozaev
