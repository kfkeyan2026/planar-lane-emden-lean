import PaperFiniteSuperlevelNormalizedDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Four actual inverse-energy weak limits with finite support. This record
is constructed below from the original hypotheses and contains no flux or mass identity. -/
structure InverseEnergyFiniteData (D:Domain) (p q:ℕ→ℝ)
    (hp:∀n,1<p n) (hq:∀n,1<q n) (Z:∀n,Solution D (p n) (q n))
    (F:Finset (closure D.region)) where
  sourceV : FiniteMeasure (closure D.region)
  sourceU : FiniteMeasure (closure D.region)
  energyV : FiniteMeasure (closure D.region)
  energyU : FiniteMeasure (closure D.region)
  weakV : Tendsto (fun n=>Real.toNNReal ((solutionEnergy (Z n))⁻¹) • domainPowerClosureFinite D
    (Z n).v (Z n).continuous_v (p n) (by linarith [hp n])) atTop (𝓝 sourceV)
  weakU : Tendsto (fun n=>Real.toNNReal ((solutionEnergy (Z n))⁻¹) • domainPowerClosureFinite D
    (Z n).u (Z n).continuous_u (q n) (by linarith [hq n])) atTop (𝓝 sourceU)
  weakEnergyV : Tendsto (fun n=>Real.toNNReal ((solutionEnergy (Z n))⁻¹) • domainPowerClosureFinite D
    (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n])) atTop (𝓝 energyV)
  weakEnergyU : Tendsto (fun n=>Real.toNNReal ((solutionEnergy (Z n))⁻¹) • domainPowerClosureFinite D
    (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n])) atTop (𝓝 energyU)
  supportV : (sourceV:Measure (closure D.region)).support⊆(F:Set (closure D.region))
  supportU : (sourceU:Measure (closure D.region)).support⊆(F:Set (closure D.region))
  supportEnergyV : (energyV:Measure (closure D.region)).support⊆(F:Set (closure D.region))
  supportEnergyU : (energyU:Measure (closure D.region)).support⊆(F:Set (closure D.region))

theorem inverse_energy_finite_data_extraction (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {M:ℝ} (hM:0 ≤ M)
    (hu:∀n,∀x∈D.region,(Z n).u x ≤ M) (hv:∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (hfinite:FiniteSuperlevelBelowOne D.region (F.image Subtype.val) (fun n=>(Z n).v)) :
    ∃k:ℕ→ℕ,StrictMono k ∧ Nonempty (InverseEnergyFiniteData D (p∘k) (q∘k)
      (fun n=>hp (k n)) (fun n=>hq (k n)) (fun n=>Z (k n)) F) := by
  obtain ⟨k,hk,α,β,μ,ν,hα,hβ,hμ,hν⟩ := inverse_energy_four_measure_subsequence D hg hconn p q hp hq hpt hqt Z
  have hsmall (K:Set Plane) (hK:IsCompact K) (hKD:K⊆closure D.region) (hKF:∀a∈F,(a:Plane)∉K) :=
    finite_superlevel_inverse_energy_sources_decay D hg hconn p q hp hq hpt hqt Z hM hu hv F hF hfinite hK hKD hKF
  have hpower (K:Set Plane) (hK:IsCompact K) (hKD:K⊆closure D.region) (hKF:∀a∈F,(a:Plane)∉K) :=
    finite_superlevel_inverse_energy_powers_decay D hg hconn p q hp hq hpt hqt Z hM hu hv F hF hfinite hK hKD hKF
  have hs n : 0 ≤ (solutionEnergy (Z (k n)))⁻¹ :=
    (inv_pos.mpr (actual_energy_pos D (hp (k n)) (hq (k n)) (Z (k n)))).le
  refine ⟨k,hk,⟨⟨α,β,μ,ν,hα,hβ,hμ,hν,?_,?_,?_,?_⟩⟩⟩
  · apply scaled_source_limit_support_finite D (fun n=>(Z (k n)).v)
      (fun n=>(Z (k n)).continuous_v) (fun n=>(Z (k n)).positive_v)
      (fun n=>p (k n)) (fun n=>(solutionEnergy (Z (k n)))⁻¹) (fun n=>by linarith [hp (k n)]) hs hα F
    intro K hK hKD hKF ε hε
    filter_upwards [hk.tendsto_atTop.eventually (hsmall K hK hKD hKF ε hε)] with n hn x hx
    exact (le_abs_self _).trans (hn x hx).1.le
  · apply scaled_source_limit_support_finite D (fun n=>(Z (k n)).u)
      (fun n=>(Z (k n)).continuous_u) (fun n=>(Z (k n)).positive_u)
      (fun n=>q (k n)) (fun n=>(solutionEnergy (Z (k n)))⁻¹) (fun n=>by linarith [hq (k n)]) hs hβ F
    intro K hK hKD hKF ε hε
    filter_upwards [hk.tendsto_atTop.eventually (hsmall K hK hKD hKF ε hε)] with n hn x hx
    exact (le_abs_self _).trans (hn x hx).2.le
  · apply scaled_source_limit_support_finite D (fun n=>(Z (k n)).v)
      (fun n=>(Z (k n)).continuous_v) (fun n=>(Z (k n)).positive_v)
      (fun n=>p (k n)+1) (fun n=>(solutionEnergy (Z (k n)))⁻¹) (fun n=>by linarith [hp (k n)]) hs hμ F
    intro K hK hKD hKF ε hε
    filter_upwards [hk.tendsto_atTop.eventually (hpower K hK hKD hKF ε hε)] with n hn x hx
    exact (le_abs_self _).trans (hn x hx).1.le
  · apply scaled_source_limit_support_finite D (fun n=>(Z (k n)).u)
      (fun n=>(Z (k n)).continuous_u) (fun n=>(Z (k n)).positive_u)
      (fun n=>q (k n)+1) (fun n=>(solutionEnergy (Z (k n)))⁻¹) (fun n=>by linarith [hq (k n)]) hs hν F
    intro K hK hKD hKF ε hε
    filter_upwards [hk.tendsto_atTop.eventually (hpower K hK hKD hKF ε hε)] with n hn x hx
    exact (le_abs_self _).trans (hn x hx).2.le

end PlanarArxiv.Concentration
