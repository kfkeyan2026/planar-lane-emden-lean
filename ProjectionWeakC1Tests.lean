import ProjectionDifferenceCalculus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace
namespace RadialPower.ProjectionBoundaryRegularity
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem integral_mul_tendsto_of_l2_approx {Ω : Set E}
    {f : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    {v : ℕ → E → ℝ} {u : E → ℝ}
    (hv : ∀ n, MemLp (v n) 2 (volume.restrict Ω))
    (hu : MemLp u 2 (volume.restrict Ω))
    (ht : Tendsto (fun n => eLpNorm (fun x => v n x-u x) 2 (volume.restrict Ω))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω, f x*v n x) atTop (𝓝 (∫ x in Ω, f x*u x)) := by
  have hlp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' v hv u hu).mpr ht
  have hi := (tendsto_const_nhds (x := hf.toLp f)).inner (𝕜 := ℝ) hlp
  have he (n : ℕ) : (∫ x in Ω, f x*v n x) = ⟪hf.toLp f,(hv n).toLp (v n)⟫_ℝ := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using integral_inner_eq_L2 hf (hv n)
  have hu' : (∫ x in Ω, f x*u x) = ⟪hf.toLp f,hu.toLp u⟫_ℝ := by
    simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using integral_inner_eq_L2 hf hu
  simpa only [he, hu'] using hi

/-- The distributional first-derivative identity extends to genuine H01
tests by their actual smooth approximation, with no strengthened definition. -/
theorem weakPartial_integral_H01 {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {f g : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) (hd : DeGiorgi.HasWeakPartialDeriv i g f Ω)
    {φ : E → ℝ} (hφ : DeGiorgi.MemH01 φ Ω)
    (wφ : DeGiorgi.MemW1pWitness 2 φ Ω) :
    (∫ x in Ω, f x*wφ.weakGrad x i) = -(∫ x in Ω, g x*φ x) := by
  obtain ⟨_,w₀,ψ,hψ,hψc,hψs,hlim,hgradlim⟩ := hφ
  have hψLp (n : ℕ) : MemLp (ψ n) 2 (volume.restrict Ω) :=
    ((hψ n).continuous.memLp_of_hasCompactSupport (hψc n)).restrict Ω
  have hgradLp (n : ℕ) : MemLp
      (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) :=
    (((hψ n).continuous_fderiv (by simp)).clm_apply continuous_const |>.memLp_of_hasCompactSupport
      ((hψc n).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1))).restrict Ω
  have hleft := integral_mul_tendsto_of_l2_approx hf hgradLp
    (w₀.weakGrad_component_memLp i) (hgradlim i)
  have hright := (integral_mul_tendsto_of_l2_approx hg hψLp w₀.memLp hlim).neg
  have heq : (∫ x in Ω, f x*w₀.weakGrad x i) = -(∫ x in Ω, g x*φ x) :=
    tendsto_nhds_unique hleft (hright.congr' (.of_forall fun n => (hd (ψ n) (hψ n) (hψc n) (hψs n)).symm))
  have hae := DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (wφ.isWeakGrad i) (w₀.isWeakGrad i)
    ((wφ.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
    ((w₀.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  refine (integral_congr_ae ?_).trans heq
  filter_upwards [hae] with x hx
  rw [hx]

def compactC1SobolevWitness {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    DeGiorgi.MemW1pWitness 2 φ Ω where
  memLp := (hφ.continuous.memLp_of_hasCompactSupport hc).restrict Ω
  weakGrad := fun x => WithLp.toLp 2 (fun i => (fderiv ℝ φ x) (EuclideanSpace.single i 1))
  weakGrad_component_memLp := by
    intro i
    exact (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hc.fderiv_apply (𝕜 := ℝ) _)).restrict Ω
  isWeakGrad := by
    intro i
    exact DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ hφ

theorem compactC1_memH01_generic [NeZero d] {Ω : Set E} (hΩ : IsOpen Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) : DeGiorgi.MemH01 φ Ω := by
  have hm : DeGiorgi.MemW1p (ENNReal.ofReal (2 : ℝ)) φ Ω := by
    simpa using (compactC1SobolevWitness hΩ hφ hc).memW1p
  simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset hΩ
    (p := 2) (by norm_num) hm hc hs

theorem weakPartial_integral_compactC1 [NeZero d] {Ω : Set E} (hΩ : IsOpen Ω)
    {i : Fin d} {f g : E → ℝ} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) (hd : DeGiorgi.HasWeakPartialDeriv i g f Ω)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ω) :
    (∫ x in Ω, f x*(fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      -(∫ x in Ω, g x*φ x) :=
  weakPartial_integral_H01 hΩ hf hg hd (compactC1_memH01_generic hΩ hφ hc hs)
    (compactC1SobolevWitness hΩ hφ hc)

end RadialPower.ProjectionBoundaryRegularity
