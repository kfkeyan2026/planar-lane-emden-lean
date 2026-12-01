import PaperIdentificationActualSourceError
import RadialEntirePlaneMass

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
namespace PlanarArxiv.Multicore
open RadialPower RadialShooting
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem LogSourceErrorBound.integral_bounds {γ δ C:ℝ} {f:Plane→ℝ}
    (h:LogSourceErrorBound γ δ C f) :
    Integrable (fun z=>Real.log ‖z‖*f z) ∧
    |∫z,f z|≤C*δ^γ ∧ |∫z,Real.log ‖z‖*f z|≤C*δ^γ := by
  have hlog:Integrable (fun z=>Real.log ‖z‖*f z):=by
    apply h.2.1.mono' (measurable_norm.log.aestronglyMeasurable.mul h.1.aestronglyMeasurable)
    exact Eventually.of_forall (fun z=>by
      change |Real.log ‖z‖*f z|≤(1+|Real.log ‖z‖|)*|f z|
      rw [abs_mul]
      nlinarith [abs_nonneg (f z)])
  refine ⟨hlog,?_,?_⟩
  · have hb:(∫z,|f z|)≤∫z,(1+|Real.log ‖z‖|)*|f z|:=
      integral_mono h.1.norm h.2.1 (fun z=>by
        change ‖f z‖≤(1+|Real.log ‖z‖|)*|f z|
        rw [Real.norm_eq_abs]
        nlinarith [mul_nonneg (abs_nonneg (Real.log ‖z‖)) (abs_nonneg (f z))])
    have hi:|∫z,f z|≤∫z,|f z|:=by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    exact hi.trans (hb.trans h.2.2.2)
  · have hb:(∫z,|Real.log ‖z‖*f z|)≤∫z,(1+|Real.log ‖z‖|)*|f z|:=
      integral_mono hlog.norm h.2.1 (fun z=>by
        change ‖Real.log ‖z‖*f z‖≤(1+|Real.log ‖z‖|)*|f z|
        rw [Real.norm_eq_abs,abs_mul]
        nlinarith [abs_nonneg (f z)])
    have hi:|∫z,Real.log ‖z‖*f z|≤∫z,|Real.log ‖z‖*f z|:=by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun z=>Real.log ‖z‖*f z)
    exact hi.trans (hb.trans h.2.2.2)

theorem LogSourceErrorBound.integral_differences {γ δ C:ℝ} {f g:Plane→ℝ}
    (h:LogSourceErrorBound γ δ C (fun z=>f z-g z))
    (hg:Integrable g) (hlg:Integrable (fun z=>Real.log ‖z‖*g z)) :
    Integrable f ∧ Integrable (fun z=>Real.log ‖z‖*f z) ∧
    |(∫z,f z)-(∫z,g z)|≤C*δ^γ ∧
    |(∫z,Real.log ‖z‖*f z)-(∫z,Real.log ‖z‖*g z)|≤C*δ^γ := by
  obtain ⟨hl,hmass,hmoment⟩:=h.integral_bounds
  have hf:Integrable f:=by
    have he:f=(fun z=>f z-g z)+g:=by funext z; simp only [Pi.add_apply,sub_add_cancel]
    rw [he]
    exact h.1.add hg
  have hlf:Integrable (fun z=>Real.log ‖z‖*f z):=by
    have he:(fun z=>Real.log ‖z‖*f z)=
        (fun z=>Real.log ‖z‖*(f z-g z))+(fun z=>Real.log ‖z‖*g z):=by
      funext z
      simp only [Pi.add_apply]
      ring
    rw [he]
    exact hl.add hlg
  refine ⟨hf,hlf,?_,?_⟩
  · rwa [integral_sub hf hg] at hmass
  · simpa only [mul_sub,integral_sub hlf hlg] using hmoment

theorem finite_radial_source_integrals {p q s:ℝ} (a:PowerSolution p q s) :
    (∫z:Plane,powerSource p (a.v ‖z‖))=2*Real.pi*massA a ∧
    (∫z:Plane,powerSource q (a.u ‖z‖))=2*Real.pi*massB a ∧
    (∫z:Plane,Real.log ‖z‖*powerSource p (a.v ‖z‖))=2*Real.pi*(tailC a-s) ∧
    (∫z:Plane,Real.log ‖z‖*powerSource q (a.u ‖z‖))=2*Real.pi*tailD a := by
  refine ⟨?_,?_,?_,?_⟩
  · exact entire_plane_radial_integral (fun r=>powerSource p (a.v r))
  · exact entire_plane_radial_integral (fun r=>powerSource q (a.u r))
  · simpa only [tailC,add_sub_cancel_left,mul_assoc] using
      entire_plane_radial_integral (fun r=>Real.log r*powerSource p (a.v r))
  · simpa only [tailD,mul_assoc] using
      entire_plane_radial_integral (fun r=>Real.log r*powerSource q (a.u r))

theorem finite_radial_source_integrability {p q s:ℝ} (a:PowerSolution p q s)
    (hp:0<p) (hq:0<q) (hs:-q<s) :
    Integrable (fun z:Plane=>powerSource p (a.v ‖z‖)) ∧
    Integrable (fun z:Plane=>powerSource q (a.u ‖z‖)) ∧
    Integrable (fun z:Plane=>Real.log ‖z‖*powerSource p (a.v ‖z‖)) ∧
    Integrable (fun z:Plane=>Real.log ‖z‖*powerSource q (a.u ‖z‖)) := by
  have ht:=a.exact_logarithmic_tail hp hq hs
  refine ⟨entire_plane_radial_integrable_iff _ |>.mpr ht.1,
    entire_plane_radial_integrable_iff _ |>.mpr ht.2.1,?_,?_⟩
  · apply (entire_plane_radial_integrable_iff (fun r=>Real.log r*powerSource p (a.v r))).mpr
    simpa only [mul_assoc] using ht.2.2.1
  · apply (entire_plane_radial_integrable_iff (fun r=>Real.log r*powerSource q (a.u r))).mpr
    simpa only [mul_assoc] using ht.2.2.2.1

end PlanarArxiv.Multicore
