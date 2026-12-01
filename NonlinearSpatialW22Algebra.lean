import NonlinearSpatialW22Scaling
import LinearPhysicalRoughH2Norm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace RadialPower.Residual.Spatial
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem HasActualW22Bound.add {Ω : Set E} {f g : E → ℝ} {D C : ℝ}
    (hf : HasActualW22Bound f Ω D) (hg : HasActualW22Bound g Ω C) :
    HasActualW22Bound (fun x => f x+g x) Ω (D+C) := by
  obtain ⟨w,wd,hw⟩ := hf
  obtain ⟨v,vd,hv⟩ := hg
  exact ⟨w.add v,fun i => (wd i).add (vd i),
    (w22Size_add_le w wd v vd).trans (add_le_add hw hv)⟩

theorem HasActualW22Bound.neg {Ω : Set E} {f : E → ℝ} {D : ℝ}
    (hf : HasActualW22Bound f Ω D) : HasActualW22Bound (fun x => -f x) Ω D := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul] using hf.smul (-1)

theorem HasActualW22Bound.sub {Ω : Set E} {f g : E → ℝ} {D C : ℝ}
    (hf : HasActualW22Bound f Ω D) (hg : HasActualW22Bound g Ω C) :
    HasActualW22Bound (fun x => f x-g x) Ω (D+C) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Changing a source representative on a null set retains its actual
weak derivatives and the exact quantitative Sobolev size. -/
theorem HasActualW22Bound.congr_ae {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E → ℝ} {D : ℝ} (hf : HasActualW22Bound f Ω D)
    (he : f =ᵐ[volume.restrict Ω] g) : HasActualW22Bound g Ω D := by
  obtain ⟨w,wd,hw⟩ := hf
  let v := sobolevRepresentativeWitness w he
  exact ⟨v,wd,by rw [w22Size_congr_ae hΩ v wd w wd he.symm]; exact hw⟩

theorem HasActualW22Bound.congr {Ω : Set E} (hΩ : IsOpen Ω)
    {f g : E → ℝ} {D : ℝ} (hf : HasActualW22Bound f Ω D)
    (he : EqOn f g Ω) : HasActualW22Bound g Ω D :=
  hf.congr_ae hΩ ((ae_restrict_mem hΩ.measurableSet).mono (fun _ hx => he hx))

theorem HasActualW22Bound.restrict {Ω U : Set E} (hU : IsOpen U)
    (hsub : U ⊆ Ω) {f : E → ℝ} {D : ℝ} (hf : HasActualW22Bound f Ω D) :
    HasActualW22Bound f U D := by
  obtain ⟨w,wd,hw⟩ := hf
  refine ⟨w.restrict hU hsub,fun i => (wd i).restrict hU hsub,?_⟩
  exact (ProjectionBoundaryGeometry.w22Size_restrict_le hU hsub w wd
    (w.restrict hU hsub) (fun i => (wd i).restrict hU hsub)).trans hw

end RadialPower.Residual.Spatial
