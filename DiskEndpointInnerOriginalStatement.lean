import DiskEndpointInnerCanonicalParameter
import DiskEndpointInnerGaussianProfiles
import DiskEndpointInnerNormalizedTightness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner
local notation "E" => PlanarPDE.Plane

/-- Every field is a conclusion about the same original positive disk
solutions. No profile, moment, parameter or compactness conclusion is an
input. Extended radial mass retains genuine divergent integrals. -/
structure OriginalEndpointInnerConclusions (z : ℕ → Exponents)
    (S : ∀n,PlanarPDE.Solution PlanarPDE.unitDisk (exponentP (z n)) (exponentQ (z n))) : Prop where
  actual_centers : ∀n,(S n).u 0=centerM (z n) ∧ (S n).v 0=centerN (z n)
  actual_source_masses : ∀n,
    (∫x in PlanarPDE.unitDisk.region,(S n).v x^(exponentP (z n)))=2*Real.pi*physicalMassA (z n) ∧
    (∫x in PlanarPDE.unitDisk.region,(S n).u x^(exponentQ (z n)))=2*Real.pi*physicalMassB (z n)
  actual_normalization : ∀n,0 < centralScale (z n) ∧
    (centralScale (z n))^2=centerM (z n)/(exponentQ (z n)*(centerN (z n))^(exponentP (z n))) ∧
    centralTau (z n)=exponentP (z n)*(centerM (z n))^(exponentQ (z n)+1)/
      (exponentQ (z n)*(centerN (z n))^(exponentP (z n)+1)) ∧
    ∀x:E,centralScale (z n)*‖x‖ ≤ 1 →
      physicalZ (z n) (S n) x=centralZ (z n) ‖x‖ ∧ physicalW (z n) (S n) x=centralW (z n) ‖x‖
  shrinking_scale : Tendsto (fun n => centralScale (z n)) atTop (𝓝 0)
  height_law : ∃C : ℝ,0 < C ∧ ∀ᶠn in atTop,
    |2*centerN (z n)/(exponentP (z n)*physicalMassB (z n))-
      Real.log (exponentQ (z n))/exponentP (z n)-Real.log (centerN (z n))| ≤ C/exponentP (z n)
  finite_logarithmic_height : ∀L : ℝ,
    Tendsto (fun n => Real.log (exponentQ (z n))/exponentP (z n)) atTop (𝓝 L) →
    0 ≤ L ∧ ∃H : ℝ,Real.exp 1 ≤ H ∧ heightCoordinate H=L ∧
      Tendsto (fun n => centerN (z n)) atTop (𝓝 H) ∧
      (∀H':ℝ,Real.exp 1 ≤ H' → heightCoordinate H'=L → H'=H) ∧
      (L=0 → H=Real.exp 1) ∧ (0<L → Real.exp 1 < H)
  infinite_logarithmic_height :
    Tendsto (fun n => Real.log (exponentQ (z n))/exponentP (z n)) atTop atTop →
    Tendsto (fun n => centerN (z n)) atTop atTop ∧
      Tendsto (fun n => centerN (z n)/(Real.log (exponentQ (z n))/exponentP (z n))) atTop (𝓝 (Real.exp 1))
  endpoint_parameters : ∀H : ℝ,∀hH : Real.exp 1 ≤ H,
    0 < heightParameter H hH ∧
    EndpointRadial.massB (heightProfile H hH)=ENNReal.ofReal (2*Real.exp 1/H) ∧
    heightParameter H hH*(∫r in Ioi 0,r*Real.exp ((heightProfile H hH).z r))=2*Real.exp 1/H ∧
    (∀σ : ℝ,∀hσ : 0 ≤ σ,
      EndpointRadial.massB (EndpointRadial.globalSolution σ hσ)=ENNReal.ofReal (2*Real.exp 1/H) →
      σ=heightParameter H hH) ∧
    extendedRadialMass (heightProfile H hH).w=⊤ ∧
    (H=Real.exp 1 → EndpointRadial.massB (heightProfile H hH)=2) ∧
    (Real.exp 1 < H → 0 < EndpointRadial.massB (heightProfile H hH) ∧ EndpointRadial.massB (heightProfile H hH)<2)
  finite_height_profiles : ∀H : ℝ,Tendsto (fun n => centerN (z n)) atTop (𝓝 H) →
    ∃hH : Real.exp 1 ≤ H,
      Tendsto (fun n => centralTau (z n)) atTop (𝓝 (heightParameter H hH)) ∧
      ∀R≥0,∀ε>0,∀ᶠn in atTop,∀x:E,‖x‖ ≤ R → physicalC2Distance (z n) (S n) (heightProfile H hH) x < ε
  gaussian_core : Tendsto (fun n => centerN (z n)) atTop atTop →
    Tendsto (fun n => centralTau (z n)) atTop (𝓝 0) ∧
    (∀R≥0,∀ε>0,∀ᶠn in atTop,∀x:E,‖x‖ ≤ R → gaussianC2Distance (z n) (S n) x < ε) ∧
    Tendsto (fun n => centerN (z n)*centralTau (z n)) atTop (𝓝 (Real.exp 1)) ∧
    Tendsto (fun n => ∫x:E,|physicalDensity (z n) (S n) x-Real.exp (-‖x‖^2/4)/(4*Real.pi)|) atTop (𝓝 0)
  actual_probability_density : ∀n,physicalDensity (z n) (S n)=centralDensity (z n) ∧
    (∫x:E,physicalDensity (z n) (S n) x)=1
  normalized_log_origin_tight : ∀ε>0,∃δ>0,δ ≤ 1 ∧ ∀n,
    (∫r in 0..δ,radialSourceWeight r*powerSource (exponentQ (z n)) (centralZ (z n) r))/centralJ (z n) < ε
  normalized_log_tail_tight : ∀ε>0,∃R≥1,∀ᶠn in atTop,
    (∫r in Ioi R,radialSourceWeight r*powerSource (exponentQ (z n)) (centralZ (z n) r))/centralJ (z n) < ε
  other_source_escape : ∀R>0,
    Tendsto (fun n => (∫x in Metric.ball (0:E) (centralScale (z n)*R),(S n).v x^(exponentP (z n)))/
      (∫x in PlanarPDE.unitDisk.region,(S n).v x^(exponentP (z n)))) atTop (𝓝 0)

/-- Complete original endpoint peak law and actual central profiles,
including arbitrary oscillating paths in the tightness assertions. -/
theorem original_disk_endpoint_actual_inner (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    (S : ∀n,PlanarPDE.Solution PlanarPDE.unitDisk (exponentP (z n)) (exponentQ (z n))) :
    OriginalEndpointInnerConclusions z S := by
  refine {
    actual_centers := ?_
    actual_source_masses := fun n => actual_plane_source_masses (z n) (S n)
    actual_normalization := ?_
    shrinking_scale := actual_central_scale_tendsto_zero z hp hq hr
    height_law := actual_height_error_bound z hp hq hr
    finite_logarithmic_height := ?_
    infinite_logarithmic_height := actual_infinite_logarithmic_height z hp hq hr
    endpoint_parameters := ?_
    finite_height_profiles := ?_
    gaussian_core := ?_
    actual_probability_density := ?_
    normalized_log_origin_tight := ?_
    normalized_log_tail_tight := actual_normalized_logarithmic_tail_tight z hp hq hr
    other_source_escape := fun _ hR => actual_physical_other_source_escape z hp hq hr S hR
  }
  · intro n
    have hi := actual_central_profile_identity (z n).2.1 (z n).2.2 (S n)
    exact ⟨hi.1,hi.2.1⟩
  · intro n
    exact ⟨centralScale_pos (z n),centralScale_sq (z n),centralTau_original_formula (z n),
      (actual_central_profile_identity (z n).2.1 (z n).2.2 (S n)).2.2⟩
  · intro L hL
    obtain ⟨hL0,H,hH,he,hN,hu⟩ := actual_finite_logarithmic_height z hp hq hr hL
    exact ⟨hL0,H,hH,he,hN,hu,heightCoordinate_endpoint_cases hH he⟩
  · intro H hH
    exact ⟨heightParameter_pos H hH,(heightParameter_spec H hH).1,heightParameter_integral H hH,
      (heightParameter_spec H hH).2,heightParameter_endpoint_properties H hH⟩
  · intro H hN
    have hH := actual_finite_height_ge_e z hp hq hr hN
    have ht := actual_heightParameter_tendsto z hp hq hr hH hN
    exact ⟨hH,ht,fun _ hR _ hε => actual_physical_C2_tendsto z hp hq hr S
      (heightParameter_pos H hH).le ht (heightProfile H hH) hR hε⟩
  · intro hN
    exact ⟨actual_tau_tendsto_zero_of_height_infinite z hp hq hr hN,
      fun _ hR _ hε => actual_physical_gaussian_C2 z hp hq hr S hN hR hε,
      (actual_gaussian_mass_limit z hp hq hr hN).2,actual_physical_gaussian_probability_L1 z hp hq hr S hN⟩
  · intro n
    refine ⟨physicalDensity_eq (z n) (S n),?_⟩
    rw [physicalDensity_eq,centralDensity_mass]
  · intro ε hε
    obtain ⟨δ,hδ,hδ1,ht⟩ := actual_normalized_logarithmic_origin_tight ε hε
    exact ⟨δ,hδ,hδ1,fun n => ht (z n)⟩

end DiskEndpointInner
