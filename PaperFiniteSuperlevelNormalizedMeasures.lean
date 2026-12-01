import PaperFiniteSuperlevelSourceCompactness
import PaperFiniteSuperlevelEnergyRelative
import PaperSourceTotalMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

theorem actual_energy_pos (D:Domain) {p q:ℝ} (hp:1<p) (hq:1<q) (Z:Solution D p q) :
    0<solutionEnergy Z := by
  have he := (LevelTest.solution_energy D hp hq Z).2.1
  change solutionEnergy Z=_ at he
  rw [he]
  exact domain_positive_power_integral_pos D Z.continuous_v Z.positive_v (by linarith)

theorem inverse_energy_power_probabilities (D:Domain) {p q:ℝ}
    (hp:1<p) (hq:1<q) (Z:Solution D p q) :
    Real.toNNReal (solutionEnergy Z)⁻¹ •
      domainPowerClosureFinite D Z.v Z.continuous_v (p+1) (by linarith) =
      (domainPowerClosureProbability D Z.v Z.continuous_v Z.positive_v (p+1) (by linarith)).toFiniteMeasure ∧
    Real.toNNReal (solutionEnergy Z)⁻¹ •
      domainPowerClosureFinite D Z.u Z.continuous_u (q+1) (by linarith) =
      (domainPowerClosureProbability D Z.u Z.continuous_u Z.positive_u (q+1) (by linarith)).toFiniteMeasure := by
  have hE := actual_energy_pos D hp hq Z
  obtain ⟨_,heV,heUV⟩ := LevelTest.solution_energy D hp hq Z
  change solutionEnergy Z=(∫x in D.region,(Z.v x)^(p+1)) at heV
  have heU : solutionEnergy Z=(∫x in D.region,(Z.u x)^(q+1)) := heV.trans heUV
  constructor
  · rw [domainPowerClosureFinite_eq_mass_smul D Z.continuous_v Z.positive_v (by linarith : 0<p+1),
      ←heV,smul_smul,←Real.toNNReal_mul (inv_nonneg.mpr hE.le),inv_mul_cancel₀ hE.ne',Real.toNNReal_one,one_smul]
  · rw [domainPowerClosureFinite_eq_mass_smul D Z.continuous_u Z.positive_u (by linarith : 0<q+1),
      ←heU,smul_smul,←Real.toNNReal_mul (inv_nonneg.mpr hE.le),inv_mul_cancel₀ hE.ne',Real.toNNReal_one,one_smul]

/-- Four simultaneous weak limits at the inverse-energy scale. Compactness
uses the proven source-to-energy bound; it does not assume bounded P E. -/
theorem inverse_energy_four_measure_subsequence (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) :
    ∃k:ℕ→ℕ,StrictMono k ∧ ∃α β μ ν:FiniteMeasure (closure D.region),
      Tendsto (fun n=>Real.toNNReal (solutionEnergy (Z (k n)))⁻¹ • domainPowerClosureFinite D
        (Z (k n)).v (Z (k n)).continuous_v (p (k n)) (by linarith [hp (k n)])) atTop (𝓝 α) ∧
      Tendsto (fun n=>Real.toNNReal (solutionEnergy (Z (k n)))⁻¹ • domainPowerClosureFinite D
        (Z (k n)).u (Z (k n)).continuous_u (q (k n)) (by linarith [hq (k n)])) atTop (𝓝 β) ∧
      Tendsto (fun n=>Real.toNNReal (solutionEnergy (Z (k n)))⁻¹ • domainPowerClosureFinite D
        (Z (k n)).v (Z (k n)).continuous_v (p (k n)+1) (by linarith [hp (k n)])) atTop (𝓝 μ) ∧
      Tendsto (fun n=>Real.toNNReal (solutionEnergy (Z (k n)))⁻¹ • domainPowerClosureFinite D
        (Z (k n)).u (Z (k n)).continuous_u (q (k n)+1) (by linarith [hq (k n)])) atTop (𝓝 ν) := by
  let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
  have hE n := actual_energy_pos D (hp n) (hq n) (Z n)
  obtain ⟨c,_hc,hbud⟩ := solution_source_energy_relative_budget D hg hconn p q hpt hqt Z
  have hsrc : ∀ᶠn in atTop,
      (solutionEnergy (Z n))⁻¹*(∫x in D.region,((Z n).v x)^(p n)) ≤ 3 ∧
      (solutionEnergy (Z n))⁻¹*(∫x in D.region,((Z n).u x)^(q n)) ≤ 3 := by
    filter_upwards [hbud] with n hn
    constructor
    · calc
        _ ≤ (solutionEnergy (Z n))⁻¹*(3*solutionEnergy (Z n)) := mul_le_mul_of_nonneg_left hn.2.1 (inv_pos.mpr (hE n)).le
        _ = 3 := by field_simp [(hE n).ne' ]
    · calc
        _ ≤ (solutionEnergy (Z n))⁻¹*(3*solutionEnergy (Z n)) := mul_le_mul_of_nonneg_left hn.2.2 (inv_pos.mpr (hE n)).le
        _ = 3 := by field_simp [(hE n).ne' ]
  obtain ⟨j,hj,α,β,hα,hβ⟩ := solution_scaled_sources_subsequence D p q
    (fun n=>(solutionEnergy (Z n))⁻¹) (fun n=>by linarith [hp n])
    (fun n=>by linarith [hq n]) (fun n=>(inv_pos.mpr (hE n)).le) Z hsrc
  let μn := fun n=>domainPowerClosureProbability D (Z (j n)).v (Z (j n)).continuous_v
    (Z (j n)).positive_v (p (j n)+1) (by linarith [hp (j n)])
  let νn := fun n=>domainPowerClosureProbability D (Z (j n)).u (Z (j n)).continuous_u
    (Z (j n)).positive_u (q (j n)+1) (by linarith [hq (j n)])
  obtain ⟨l,hl,μ,ν,hμ,hν⟩ := scaled_probability_pair_subsequence μn νn (fun _=>1) (fun _=>1)
    (fun _=>zero_le_one) (fun _=>zero_le_one) (M:=1) (Eventually.of_forall fun _=>⟨le_rfl,le_rfl⟩)
  simp only [Real.toNNReal_one,one_smul] at hμ hν
  refine ⟨j∘l,hj.comp hl,α,β,μ,ν,?_,?_,?_,?_⟩
  · exact hα.comp hl.tendsto_atTop
  · exact hβ.comp hl.tendsto_atTop
  · convert hμ using 1
    funext n
    exact (inverse_energy_power_probabilities D (hp (j (l n))) (hq (j (l n))) (Z (j (l n)))).1
  · convert hν using 1
    funext n
    exact (inverse_energy_power_probabilities D (hp (j (l n))) (hq (j (l n))) (Z (j (l n)))).2

end PlanarArxiv.Concentration
