import PaperEndpointPeak
import PaperLocalPowerSqueeze
import PaperActualMassProduct
import PaperPohozaevMassLimit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open PlanarPDE.LeastEnergy.Actual
open RadialPower.ProjectedLinear RadialPower.ReducedEquations
open scoped Topology ContDiff ENNReal
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The literal local power energy is bounded by the original physical
peak times the local source mass, on any measurable interior observation set. -/
theorem local_power_energy_le_peak_mass (D : Domain) {w : Plane → ℝ}
    (hw : ContinuousOn w (closure D.region)) (hpos : ∀ x ∈ D.region, 0 < w x)
    {b : ℝ} (hb : 0 ≤ b) {S : Set Plane} (hSm : MeasurableSet S) (hS : S ⊆ D.region) :
    (∫ x in S, (w x)^(b+1)) ≤ PlanarPDE.peak D w*(∫ x in S, (w x)^b) := by
  have hi : IntegrableOn (fun x => (w x)^b) S :=
    ((hw.rpow_const (fun _ _ => Or.inr hb)).integrableOn_compact D.compact).mono_set
      (hS.trans subset_closure)
  have hi1 : IntegrableOn (fun x => (w x)^(b+1)) S :=
    ((hw.rpow_const (fun _ _ => Or.inr (by linarith : 0 ≤ b+1))).integrableOn_compact D.compact).mono_set
      (hS.trans subset_closure)
  rw [←integral_const_mul]
  apply integral_mono_ae hi1 (hi.const_mul _)
  filter_upwards [ae_restrict_mem hSm] with x hx
  rw [Real.rpow_add (hpos x (hS hx)),Real.rpow_one]
  have hh := mul_le_mul_of_nonneg_left
    (PlanarPDE.le_peak D hw (subset_closure (hS hx)))
    (Real.rpow_nonneg (hpos x (hS hx)).le b)
  simpa only [mul_comm] using hh

/-- Endpoint source coefficients at every actual atom, derived by the
local Holder/peak squeeze and the genuine scalar Pohozaev mass product. -/
theorem actual_endpoint_source_coefficients (D : Domain)
    (hg : ∀ x ∈ frontier D.region, C2GraphBoundaryAt D.region x)
    {K : Set Plane} {L : ℝ} (A : AtomicEnergyData D K L)
    (p q : ℕ → ℝ) (hp : ∀ n, 0 < p n) (hq : ∀ n, 0 < q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀ n, Solution D (p n) (q n))
    {B : ℝ} (hB : ∀ n, P (p n) (q n)*solutionEnergy (Z n) ≤ B)
    (hμ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 A.measureV))
    (hν : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 A.measureU))
    (hKD : K ⊆ D.region)
    (α β : FiniteMeasure (closure D.region))
    (hα : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n) (hp n)) atTop (𝓝 α))
    (hβ : Tendsto (fun n => Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n) (hq n)) atTop (𝓝 β))
    (hαa : (α : Measure (closure D.region))=
      ∑ a ∈ A.points, ENNReal.ofReal ((α : Measure (closure D.region)).real {a}) • Measure.dirac a)
    (hβa : (β : Measure (closure D.region))=
      ∑ a ∈ A.points, ENNReal.ofReal ((β : Measure (closure D.region)).real {a}) • Measure.dirac a)

    (hratio : Tendsto (fun n => q n/p n) atTop atTop) :
    ∀ a ∈ A.points,
      (α : Measure (closure D.region)).real {a}=8*Real.pi ∧
      (β : Measure (closure D.region)).real {a}=A.weightU a := by
  classical
  have hP (n : ℕ) : 0 < P (p n) (q n) := by
    unfold P
    exact div_pos (mul_pos (mul_pos (by norm_num) (hp n)) (hq n)) (add_pos (hp n) (hq n))
  have hpeak := actual_endpoint_small_peak D p q hp hq hpt hqt hratio Z hB
  have hmass : 0 < atomMass := by unfold atomMass; positivity
  intro a ha
  obtain ⟨r,hr,hball,hsep₀⟩ := finite_interior_isolating_radius D.isOpen
    (A.points.image Subtype.val) (hKD (A.centers a ha))
  have hsep : ∀ z ∈ A.points, z ≠ a → r < dist z a := by
    intro z hz hza
    exact hsep₀ z (Finset.mem_image.mpr ⟨z,hz,rfl⟩) (fun he => hza (Subtype.ext he))
  have hθ : 0 < A.weightU a := hmass.trans_le (A.lowerU a ha)
  have henergy := scaled_power_closedBall_limit D (fun n => (Z n).u)
    (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u)
    (fun n => q n+1) (fun n => P (p n) (q n)) (fun n => by linarith [hq n])
    (fun n => (hP n).le) hν A.points A.weightU A.atomicU ha hθ.le hr hball hsep
  have hsource := scaled_power_closedBall_limit D (fun n => (Z n).u)
    (fun n => (Z n).continuous_u) (fun n => (Z n).positive_u)
    q (fun n => P (p n) (q n)) hq (fun n => (hP n).le)
    hβ A.points (fun b => (β : Measure (closure D.region)).real {b}) hβa ha
    measureReal_nonneg hr hball hsep
  have heta : (β : Measure (closure D.region)).real {a}=A.weightU a := by
    apply local_power_mass_squeeze (fun n => P (p n) (q n)) q
      (fun n => ∫ x in closedBall (a : Plane) r, (Z n).u x^(q n+1))
      (fun n => ∫ x in closedBall (a : Plane) r, (Z n).u x^(q n))
      (fun n => PlanarPDE.peak D (Z n).u)
      (V := max (volume.real D.region) 1) (by positivity) hθ hP hq hqt
      (by
        intro n
        apply integral_nonneg_of_ae
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        exact Real.rpow_nonneg ((Z n).positive_u x (hball hx)).le _)
      (by
        intro n
        have hb := (le_abs_self (P (p n) (q n)/(q n+1))).trans
          (harmonic_coefficient_bound (hp n) (hq n)).2
        exact (div_le_iff₀ (by linarith [hq n] : 0 < q n+1)).mp hb)
      (fun n => local_power_energy_le_peak_mass D (Z n).continuous_u (Z n).positive_u
        (hq n).le measurableSet_closedBall hball)
      (fun n => PlanarPDE.AllPathSourceRobin.domain_power_local_holder D
        (Z n).continuous_u (Z n).positive_u (hq n) measurableSet_closedBall hball)
      hpeak henergy hsource
  have hproduct := actual_atomic_source_mass_product D hg A p q hp hq hpt hqt Z hB hμ hν hKD
    α β hα hβ hαa hβa ha
  rw [heta] at hproduct
  exact ⟨mul_right_cancel₀ hθ.ne' hproduct,heta⟩

end PlanarArxiv.Concentration
