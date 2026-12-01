import SignedGreenH01IntegralClosure

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.SignedGreen
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem integrable_mul_compact_test {Ω : Set E} {f φ : E → ℝ}
    (hf : ContinuousOn f Ω) (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ⊆Ω) : Integrable (fun x=>f x*φ x) := by
  have hi := ContinuousOn.integrableOn_compact (μ := volume) hc.isCompact ((hf.mono hs).mul hφ.continuousOn)
  have he : (tsupport φ).indicator (fun x=>f x*φ x)=(fun x=>f x*φ x) := by
    funext x
    by_cases hx : x∈tsupport φ
    · simp only [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,notMem_tsupport_iff_eventuallyEq.mp hx |>.self_of_nhds]
      simp
  rw [← integrable_indicator_iff (isClosed_tsupport φ).measurableSet] at hi
  change Integrable ((tsupport φ).indicator (fun x=>f x*φ x)) at hi
  rwa [he] at hi

/-- Actual C1 regularity on an open set suffices for its classical derivative
to be the real weak partial; no global extension of the function is required. -/
theorem weakPartial_of_contDiffOn {Ω : Set E} (hΩ : IsOpen Ω) {f : E → ℝ}
    (hf : ContDiffOn ℝ 1 f Ω) (i : Fin 2) :
    DeGiorgi.HasWeakPartialDeriv i (fun x=>fderiv ℝ f x (EuclideanSpace.single i 1)) f Ω := by
  intro φ hφ hc hs
  let v := EuclideanSpace.single i (1:ℝ)
  have hd : ContinuousOn (fun x=>fderiv ℝ f x v) Ω := by
    have hh := hf.continuousOn_fderivWithin hΩ.uniqueDiffOn (by norm_num)
    have he : ∀x∈Ω,fderivWithin ℝ f Ω x=fderiv ℝ f x :=
      fun x hx=>fderivWithin_of_isOpen hΩ hx
    have hh' : ContinuousOn (fderiv ℝ f) Ω := hh.congr (fun x hx=>(he x hx).symm)
    exact hh'.clm_apply continuousOn_const
  have hφd : Continuous (fun x=>fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφdc : HasCompactSupport (fun x=>fderiv ℝ φ x v) := hc.fderiv_apply (𝕜 := ℝ) v
  have hφds : tsupport (fun x=>fderiv ℝ φ x v)⊆Ω :=
    (tsupport_fderiv_apply_subset ℝ v).trans hs
  have hi1 := integrable_mul_compact_test hd hφ.continuous hc hs
  have hi2 := integrable_mul_compact_test hf.continuousOn hφd hφdc hφds
  have hi3 := integrable_mul_compact_test hf.continuousOn hφ.continuous hc hs
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1 hi2 hi3
      (fun x hx=>((hf x (hs hx)).contDiffAt (hΩ.mem_nhds (hs hx))).differentiableAt (by norm_num))
      (fun x _=>hφ.differentiable (by simp) x)
  · intro x hx
    have hz : φ x=0 := notMem_tsupport_iff_eventuallyEq.mp (fun h=>hx (hs h)) |>.self_of_nhds
    simp only [hz,mul_zero]
  · intro x hx
    have hz : fderiv ℝ φ x v=0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h=>hx (hφds h)) |>.self_of_nhds
    simp only [v] at hz
    simp only [hz,mul_zero]

theorem continuousOn_closure_memLp {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : E → F} (hf : ContinuousOn f (closure Ω)) :
    MemLp f 2 (volume.restrict Ω) := by
  let : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hΩ.measurableSet) C
    ((ae_restrict_mem hΩ.measurableSet).mono fun x hx=>hC x (subset_closure hx))

/-- A genuine C1 function on the compact domain closure has an actual W12
witness on the open domain, with its real classical gradient. A global C1
extension is not assumed. -/
def closedClassicalWitness {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hu : UniqueDiffOn ℝ (closure Ω)) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f (closure Ω)) :
    DeGiorgi.MemW1pWitness 2 f Ω where
  memLp := continuousOn_closure_memLp hΩ hb hf.continuousOn
  weakGrad := DeGiorgi.smoothGradField f
  weakGrad_component_memLp := by
    intro i
    have hi := continuousOn_closure_memLp hΩ hb
      ((hf.continuousOn_fderivWithin hu (by norm_num)).clm_apply
        (continuousOn_const : ContinuousOn (fun _ : E=>EuclideanSpace.single i (1:ℝ)) (closure Ω)))
    apply hi.ae_eq
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    change fderivWithin ℝ f (closure Ω) x (EuclideanSpace.single i 1)=
      fderiv ℝ f x (EuclideanSpace.single i 1)
    rw [fderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hx) subset_closure)]
  isWeakGrad := fun i=>weakPartial_of_contDiffOn hΩ (hf.mono subset_closure) i

end RadialPower.SignedGreen
