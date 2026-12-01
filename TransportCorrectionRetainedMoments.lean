import TransportCorrectionOperatorIdentities
import TransportCorrectionActualMoment
import TransportCorrectionBCFMoment
import TransportCorrectionMomentBound

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open ProjectedLinear Residual Residual.Spatial Matching NonlinearFixedPoint
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual BCF constraint, differentiated and integrated by parts, gives
the retained moment of the same coordinate transport of the correction. -/
theorem actual_bcf_retained_transport_moments {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : Fin N → E)
    (hinside : ∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep : ∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ ζ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hnear : ∀ᶠr in 𝓝 (0:ℝ),χ r=1) (hχcut : ∀r,2*ρ ≤ r → χ r=0)
    (hζ : ContDiff ℝ 2 ζ) (hζone : ∀r,0 ≤ r → r ≤ 13*ρ/4 → ζ r=1)
    (hζcut : ∀r,7*ρ/2 ≤ r → ζ r=0)
    (p κ : ℝ) (z : (Fin N → E) → Fin N → ℝ×ℝ) (i : Fin N) (k : Fin 2)
    (Q : ℝ → Fin N×Fin 2 → closure Ω →ᵇ ℝ)
    (w : ℝ → (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (DQ : Fin N×Fin 2 → closure Ω →ᵇ ℝ)
    (dw : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hQ : ∀j,HasDerivAt (fun t => Q t j) (DQ j) 0) (hw : HasDerivAt w dw 0)
    (hzero : ∀ᶠt in 𝓝 (0:ℝ),bcfFiniteMoment (closedIntegralCLM hΩ hb) (Q t) (w t)=0)
    (hQliteral : ∀ᶠt in 𝓝 (0:ℝ),∀j : Fin N×Fin 2,EqOn
      (translationTestingWeight χ
        (Real.exp (-physicalMatchingL p κ z j.1 (ξ+t • configurationCoordinateDirection i k)))
        ((ξ+t • configurationCoordinateDirection i k) j.1) j.2)
      (closedDatumExtension (Q t j)) Ω)
    (hwu : ContDiffOn ℝ 1 (closedDatumExtension (w 0).1) Ω)
    (hwv : ContDiffOn ℝ 1 (closedDatumExtension (w 0).2) Ω) :
    ∀j : Fin N×Fin 2,
      (∫x in Ω,translationTestingWeight χ
        (Real.exp (-physicalMatchingL p κ z j.1 ξ)) (ξ j.1) j.2 x *
        ((closedDatumExtension dw.1 x+ζ ‖x-ξ i‖*classicalPartial (closedDatumExtension (w 0).1) k x)+
         (closedDatumExtension dw.2 x+ζ ‖x-ξ i‖*classicalPartial (closedDatumExtension (w 0).2) k x))) =
      retainedTestingMoment χ ζ p κ z ξ (configurationCoordinateDirection i k) (w 0) j := by
  classical
  let u := fun x => closedDatumExtension (w 0).1 x+closedDatumExtension (w 0).2 x
  let up := fun x => closedDatumExtension dw.1 x+closedDatumExtension dw.2 x
  let δ := fun j => Real.exp (-physicalMatchingL p κ z j ξ)
  have huc : Continuous u := (closedDatumExtension (w 0).1).continuous.add
    (closedDatumExtension (w 0).2).continuous
  have hupc : Continuous up := (closedDatumExtension dw.1).continuous.add
    (closedDatumExtension dw.2).continuous
  have hordinary := bcf_zero_moments_literal_derivative hΩ hb Q w DQ dw 0 hQ hw hzero
  intro j
  have hQ₀ : EqOn (translationTestingWeight χ (δ j.1) (ξ j.1) j.2)
      (closedDatumExtension (Q 0 j)) Ω := by
    simpa only [zero_smul,add_zero,δ] using hQliteral.self_of_nhds j
  have hQc : Continuous (translationTestingWeight χ (δ j.1) (ξ j.1) j.2) :=
    (translationTestingWeight_contDiff hχ hnear _ _ _).continuous
  have hQp : IntegrableOn (fun x => closedDatumExtension (DQ j) x*u x) Ω :=
    (((closedDatumExtension (DQ j)).continuous.mul huc).continuousOn.integrableOn_compact
      hb.isCompact_closure).mono_set subset_closure
  have hup : IntegrableOn (fun x => translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x*up x) Ω :=
    ((hQc.mul hupc).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hm : (∫x in Ω,closedDatumExtension (DQ j) x*u x+
      translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x*up x)=0 := by
    rw [← hordinary j]
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    rw [hQ₀ hx]
  have hIBP := actual_testing_transport_moment_identity hΩ hρ ξ hinside hsep
    hχ hnear hχcut hζ hζone hζcut δ i j.1 k j.2 (hwu.add hwv) hQp hup hm
  have hD (x : E) (hx : x∈Ω) :
      actualTestingTransportDerivative χ ζ p κ z ξ (configurationCoordinateDirection i k) j x =
        closedDatumExtension (DQ j) x+ζ ‖x-ξ i‖ *
          classicalPartial (translationTestingWeight χ (δ j.1) (ξ j.1) j.2) k x := by
    have hh := bcf_coordinate_transport_hasDerivAt hΩ (fun t => Q t j) (DQ j) (hQ j)
      (fun η => translationTestingWeight χ (Real.exp (-physicalMatchingL p κ z j.1 η))
        (η j.1) j.2) ξ ζ i k (hQliteral.mono (fun _ ht => ht j))
      (translationTestingWeight_contDiff hχ hnear _ _ _).contDiffOn hx
    exact hh.deriv
  have hpartial (x : E) (hx : x∈Ω) : classicalPartial u k x =
      classicalPartial (closedDatumExtension (w 0).1) k x+
      classicalPartial (closedDatumExtension (w 0).2) k x := by
    unfold classicalPartial u
    have hh := (((hwu.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt.add
      ((hwv.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => closedDatumExtension (w 0).1 y+closedDatumExtension (w 0).2 y) x = _ at hh
    rw [hh,add_apply]
  calc
    _ = (∫x in Ω,translationTestingWeight χ (δ j.1) (ξ j.1) j.2 x *
          (up x+ζ ‖x-ξ i‖*classicalPartial u k x)) := by
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
      rw [hpartial x hx]
      dsimp only [up,δ]
      ring
    _ = _ := hIBP
    _ = retainedTestingMoment χ ζ p κ z ξ (configurationCoordinateDirection i k) (w 0) j := by
      congr 1
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
      rw [hD x hx]

end RadialPower.TransportCorrection
