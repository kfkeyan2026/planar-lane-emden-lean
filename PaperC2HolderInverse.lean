import PaperC2HolderGerm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace PlanarArxiv.BoundaryGeometry
open DifferentialGeometry.Analysis.Schauder

namespace HolderGerm
variable {α : ℝ≥0} {f g : ℝ → ℝ} {c : ℝ}

theorem add (hf : HolderGerm α f c) (hg : HolderGerm α g c) :
    HolderGerm α (fun x => f x+g x) c := by
  obtain ⟨S,hS,K,hK⟩ := hf
  obtain ⟨T,hT,L,hL⟩ := hg
  refine ⟨S ∩ T,inter_mem hS hT,K+L,?_⟩
  apply HolderWith.restrict_iff.mp
  convert! holderWith_add (hK.mono inter_subset_left).holderWith
    (hL.mono inter_subset_right).holderWith using 1

theorem neg (hf : HolderGerm α f c) : HolderGerm α (fun x => -f x) c := by
  obtain ⟨S,hS,K,hK⟩ := hf
  refine ⟨S,hS,K,?_⟩
  intro x hx y hy
  simpa only [edist_neg_neg] using hK x hx y hy

theorem sub (hf : HolderGerm α f c) (hg : HolderGerm α g c) :
    HolderGerm α (fun x => f x-g x) c := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end HolderGerm

/-- Actual derivative of an already constructed local inverse. -/
theorem local_inverse_deriv {u τ : ℝ → ℝ} {s : ℝ}
    (hu : DifferentiableAt ℝ u (τ s)) (hτ : DifferentiableAt ℝ τ s)
    (hdu : deriv u (τ s)≠0) (hright : u ∘ τ =ᶠ[𝓝 s] id) :
    deriv τ s=(deriv u (τ s))⁻¹ := by
  have hh := hu.hasDerivAt.comp s hτ.hasDerivAt
  have he : deriv u (τ s)*deriv τ s=1 :=
    hh.unique ((hasDerivAt_id s).congr_of_eventuallyEq hright)
  exact ((mul_eq_one_iff_inv_eq₀ hdu).mp he).symm

/-- The second derivative after a C2 change of graph parameter is computed
without using any third derivative. -/
theorem second_deriv_regraph {u v τ : ℝ → ℝ} {s : ℝ}
    (hu : ContDiffAt ℝ 2 u (τ s)) (hv : ContDiffAt ℝ 2 v (τ s))
    (hτ : ContDiffAt ℝ 2 τ s) (hdu : deriv u (τ s)≠0)
    (hright : u ∘ τ =ᶠ[𝓝 s] id) :
    deriv (deriv (v ∘ τ)) s=
      (deriv (deriv v) (τ s)*deriv u (τ s)-deriv v (τ s)*deriv (deriv u) (τ s)) /
        (deriv u (τ s))^3 := by
  have hu' : ContDiffAt ℝ 1 (deriv u) (τ s) := hu.derivWithin (by norm_num)
  have hv' : ContDiffAt ℝ 1 (deriv v) (τ s) := hv.derivWithin (by norm_num)
  have hne : ∀ᶠ t in 𝓝 s, deriv u (τ t)≠0 :=
    (hu'.continuousAt.comp hτ.continuousAt).eventually (isOpen_ne.mem_nhds hdu)
  have he : deriv (v ∘ τ) =ᶠ[𝓝 s] (fun t => deriv v (τ t)/deriv u (τ t)) := by
    filter_upwards [hτ.continuousAt.tendsto.eventually (hu.eventually (by norm_num)),
      hτ.continuousAt.tendsto.eventually (hv.eventually (by norm_num)),
      hτ.eventually (by norm_num),hne,hright.eventuallyEq_nhds] with t hut hvt hτt hnut hrt
    have hid := local_inverse_deriv (hut.differentiableAt (by norm_num))
      (hτt.differentiableAt (by norm_num)) hnut hrt
    rw [((hvt.differentiableAt (by norm_num)).hasDerivAt.comp t
      (hτt.differentiableAt (by norm_num)).hasDerivAt).deriv,hid,div_eq_mul_inv]
  have hid := local_inverse_deriv (hu.differentiableAt (by norm_num))
    (hτ.differentiableAt (by norm_num)) hdu hright
  have hτd : HasDerivAt τ ((deriv u (τ s))⁻¹) s := by
    rw [←hid]
    exact (hτ.differentiableAt (by norm_num)).hasDerivAt
  have hA := (hv'.differentiableAt one_ne_zero).hasDerivAt.comp s hτd
  have hB := (hu'.differentiableAt one_ne_zero).hasDerivAt.comp s hτd
  have hquot := (hA.div hB hdu).deriv
  rw [he.deriv_eq]
  change deriv ((deriv v ∘ τ)/(deriv u ∘ τ)) s=_
  rw [hquot]
  simp only [Function.comp_apply]
  field_simp [hdu]

/-- C2 local reparametrization preserves the original second-derivative
Holder exponent. Smooth factors require only C1 regularity. -/
theorem second_deriv_regraph_holder {α : ℝ≥0} (hα : 0<α) (hα1 : α≤1)
    {u v τ : ℝ → ℝ} {s : ℝ}
    (hu : ContDiffAt ℝ 2 u (τ s)) (hv : ContDiffAt ℝ 2 v (τ s))
    (hτ : ContDiffAt ℝ 2 τ s) (hdu : deriv u (τ s)≠0)
    (hright : u ∘ τ =ᶠ[𝓝 s] id)
    (huH : HolderGerm α (deriv (deriv u)) (τ s))
    (hvH : HolderGerm α (deriv (deriv v)) (τ s)) :
    HolderGerm α (deriv (deriv (v ∘ τ))) s := by
  have hτ1 : ContDiffAt ℝ 1 τ s := hτ.of_le (by norm_num)
  have hu1 : ContDiffAt ℝ 1 (fun t => deriv u (τ t)) s :=
    (hu.derivWithin (by norm_num)).comp s hτ1
  have hv1 : ContDiffAt ℝ 1 (fun t => deriv v (τ t)) s :=
    (hv.derivWithin (by norm_num)).comp s hτ1
  have hfactor : ContDiffAt ℝ 1 (fun t => ((deriv u (τ t))^3)⁻¹) s :=
    (hu1.pow 3).inv (pow_ne_zero 3 hdu)
  have hnum := ((hvH.comp_contDiffAt hτ1).mul hα (HolderGerm.of_contDiffAt hα1 hu1)).sub
    ((HolderGerm.of_contDiffAt hα1 hv1).mul hα (huH.comp_contDiffAt hτ1))
  have hf := hnum.mul hα (HolderGerm.of_contDiffAt hα1 hfactor)
  apply hf.of_eventuallyEq
  have hne : ∀ᶠ t in 𝓝 s, deriv u (τ t)≠0 :=
    hu1.continuousAt.eventually (isOpen_ne.mem_nhds hdu)
  filter_upwards [hτ.continuousAt.tendsto.eventually (hu.eventually (by norm_num)),
    hτ.continuousAt.tendsto.eventually (hv.eventually (by norm_num)),
    hτ.eventually (by norm_num),hne,hright.eventuallyEq_nhds] with t hut hvt hτt hnut hrt
  simpa only [Function.comp_apply,div_eq_mul_inv] using second_deriv_regraph hut hvt hτt hnut hrt

end PlanarArxiv.BoundaryGeometry
