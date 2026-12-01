import EndpointSourceTestBounds
import EndpointExhaustionDatum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.ReducedEquations
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace EndpointCompactConstruction
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
  {hg:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁:ℝ} {ξstar:Fin N→E}
  (F:EndpointCompactConstruction hΩ hb hg k₀ k₁ ξstar)

/-- Literal closed-domain testing of the actual source and energy densities. -/
def measureFunctional (p:ℝ) (hp:F.P≤p) (κ:Icc k₀ k₁) (j:Fin 4)
    (f:closure Ω→ᵇℝ) : ℝ :=
  endpointExponent p κ*(∫x in Ω,closedDatumExtension f x*F.measureDensity p hp κ j x)

theorem measureFunctional_sub (p:ℝ) (hp:F.P≤p) (κ:Icc k₀ k₁) (j:Fin 4)
    (f g:closure Ω→ᵇℝ) :
    F.measureFunctional p hp κ j (f-g)=
      F.measureFunctional p hp κ j f-F.measureFunctional p hp κ j g := by
  have hi:=(F.measureDensity_integrable_nonnegative p hp κ j).1
  have hit (a:closure Ω→ᵇℝ):IntegrableOn
      (fun x=>closedDatumExtension a x*F.measureDensity p hp κ j x) Ω:=
    hi.bdd_mul (closedDatumExtension a).continuous.aestronglyMeasurable
      (ae_of_all _ (fun x=>(closedDatumExtension a).norm_coe_le_norm x))
  have heq:(∫x in Ω,closedDatumExtension (f-g) x*F.measureDensity p hp κ j x)=
      ∫x in Ω,(closedDatumExtension f x*F.measureDensity p hp κ j x-
        closedDatumExtension g x*F.measureDensity p hp κ j x):=by
    apply setIntegral_congr_fun hΩ.measurableSet
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),
      BoundedContinuousFunction.sub_apply]
    ring
  unfold measureFunctional
  rw [heq,integral_sub (hit f) (hit g),mul_sub]

/-- The common mass bound gives the genuine functional Lipschitz estimate.
The chosen Tietze extension is used only through its values on the domain. -/
theorem path_measureFunctional_lipschitz (hk₀:0<k₀) (hk:k₀≤k₁)
    {p:ℕ→ℝ} (hp:∀n,F.P≤p n) (hpl:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁) {κ₀:ℝ} (hκ:Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 κ₀))
    (hκ₀:0<κ₀) :
    ∃M:ℝ,0<M ∧ ∀ᶠn in atTop,∀j:Fin 4,∀f g:closure Ω→ᵇℝ,
      |F.measureFunctional (p n) (hp n) (κ n) j f-
        F.measureFunctional (p n) (hp n) (κ n) j g|≤M*‖f-g‖ := by
  obtain ⟨M,hM,hbnd⟩:=F.path_four_test_bounds hk₀ hk hp hpl κ hκ hκ₀
  refine ⟨M,hM,?_⟩
  filter_upwards [hbnd] with n hn
  intro j f g
  rw [←F.measureFunctional_sub]
  simpa only [measureFunctional,closedDatumExtension_norm] using
    hn j (closedDatumExtension (f-g))

theorem path_measureFunctional_fixed (hk₀:0<k₀) (hk:k₀≤k₁)
    {p:ℕ→ℝ} (hp:∀n,F.P≤p n) (hpl:Tendsto p atTop atTop)
    (κ:ℕ→Icc k₀ k₁) {κ₀:ℝ} (hκ:Tendsto (fun n=>(κ n:ℝ)) atTop (𝓝 κ₀))
    (hκ₀:0<κ₀) (f:closure Ω→ᵇℝ) (j:Fin 4) :
    Tendsto (fun n=>F.measureFunctional (p n) (hp n) (κ n) j f) atTop
      (𝓝 (endpointMassCoefficient κ₀ j*∑i,closedDatumExtension f (ξstar i))) := by
  have hs:=(F.source hk₀ hk).source_measures p hp hpl κ κ₀ hκ hκ₀ (closedDatumExtension f)
  have he:=F.energy.energy_measures p hp hpl κ κ₀ hκ hκ₀ (closedDatumExtension f)
  have hr:Tendsto (fun n=>endpointExponentRatio (κ n)) atTop
      (𝓝 (endpointExponentRatio κ₀)):=by
    unfold endpointExponentRatio
    exact ((tendsto_const_nhds.mul hκ).div (tendsto_const_nhds.add hκ) (by positivity))
  have hm:=endpointExponentRatio_radialB hκ₀
  have normalize (b s:ℝ):endpointExponentRatio κ₀*(2*Real.pi*b*radialB κ₀*s)=
      8*Real.pi*b*s:=by
    calc
      _=2*Real.pi*b*(endpointExponentRatio κ₀*radialB κ₀)*s:=by ring
      _=_:=by rw [hm]; ring
  fin_cases j
  · have hh:=hr.mul hs.1
    rw [normalize] at hh
    simpa [measureFunctional,measureDensity,endpointExponent,endpointMassCoefficient,mul_assoc] using hh
  · have hh:=hr.mul hs.2
    rw [normalize] at hh
    simpa [measureFunctional,measureDensity,endpointExponent,endpointMassCoefficient,mul_assoc] using hh
  · have hh:=hr.mul he.1
    rw [normalize] at hh
    simpa [measureFunctional,measureDensity,endpointExponent,endpointMassCoefficient,mul_assoc] using hh
  · have hh:=hr.mul he.2
    rw [normalize] at hh
    simpa [measureFunctional,measureDensity,endpointExponent,endpointMassCoefficient,mul_assoc] using hh

end EndpointCompactConstruction
end RadialPower.ReducedEquations
