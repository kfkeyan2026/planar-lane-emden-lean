import PaperFiniteSuperlevelLimitData
import PaperFiniteSuperlevelEnergyAtoms
import PaperFiniteSuperlevelZeroProducts

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter MeasureTheory Metric PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The four genuine energy-normalized limits cannot coexist with P E→∞:
one energy atom forces both positive source atoms, while radial Pohozaev
forces the product of those same two coefficients to be zero. -/
theorem inverse_energy_finite_limits_contradiction (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q:ℕ→ℝ) (hp:∀n,1<p n) (hq:∀n,1<q n)
    (Z:∀n,Solution D (p n) (q n))
    (hE0:Tendsto (fun n=>solutionEnergy (Z n)) atTop (𝓝 0))
    (hPE:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop atTop)
    {M:ℝ} (hM:0 ≤ M) (hu:∀n,∀x∈D.region,(Z n).u x ≤ M)
    (hv:∀n,∀x∈D.region,(Z n).v x ≤ M)
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (A:InverseEnergyFiniteData D p q hp hq Z F)
    (G:ScaledGreenPairData D hg p q (fun n=>(solutionEnergy (Z n))⁻¹) Z F
      (fun a=>(A.sourceV:Measure (closure D.region)).real {a})
      (fun a=>(A.sourceU:Measure (closure D.region)).real {a})) : False := by
  classical
  have hαa := finite_atomic_of_support_subset A.sourceV F A.supportV
  have hβa := finite_atomic_of_support_subset A.sourceU F A.supportU
  have hμa := finite_atomic_of_support_subset A.energyV F A.supportEnergyV
  have hνa := finite_atomic_of_support_subset A.energyU F A.supportEnergyU
  have hp0 n : 0<p n := by linarith [hp n]
  have hq0 n : 0<q n := by linarith [hq n]
  have hE n := actual_energy_pos D (hp n) (hq n) (Z n)
  have hs n : 0<(solutionEnergy (Z n))⁻¹ := inv_pos.mpr (hE n)
  have hst : Tendsto (fun n=>(solutionEnergy (Z n))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hE0,Eventually.of_forall fun n=>hE n⟩)
  have htotal := scaled_source_total_mass_tendsto D (fun n=>(Z n).v)
    (fun n=>(Z n).continuous_v) (fun n=>(Z n).positive_v)
    (fun n=>p n+1) (fun n=>(solutionEnergy (Z n))⁻¹) (fun n=>by linarith [hp n])
    (fun n=>(hs n).le) A.weakEnergyV
  have hnorm n : (solutionEnergy (Z n))⁻¹*(∫x in D.region,((Z n).v x)^(p n+1))=1 := by
    have he := (LevelTest.solution_energy D (hp n) (hq n) (Z n)).2.1
    change solutionEnergy (Z n)=_ at he
    rw [←he,inv_mul_cancel₀ (hE n).ne']
  have hmass : (A.energyV:Measure (closure D.region)).real univ=1 :=
    tendsto_nhds_unique (htotal.congr hnorm) tendsto_const_nhds
  have hweight (a:closure D.region) (ha:a∈F) :
      (A.energyV:Measure (closure D.region)).real {a} ≤ M*(A.sourceV:Measure (closure D.region)).real {a} ∧
      (A.energyV:Measure (closure D.region)).real {a} ≤ M*(A.sourceU:Measure (closure D.region)).real {a} := by
    obtain ⟨r,hr,hball,hsep₀⟩ := finite_interior_isolating_radius D.isOpen (F.image Subtype.val) (hF a ha)
    have hsep : ∀z∈F,z≠a → r<dist z a := by
      intro z hz hza
      exact hsep₀ z (Finset.mem_image.mpr ⟨z,hz,rfl⟩) (fun he=>hza (Subtype.ext he))
    have hSF : ∀z∈F,(z:Plane)∉sphere (a:Plane) r := by
      intro z hz hzs
      have he := mem_sphere.mp hzs
      by_cases hza:z=a
      · subst z
        simp only [dist_self] at he
        linarith
      · have hd := hsep z hz hza
        change r<dist (z:Plane) (a:Plane) at hd
        linarith
    have heq := scaled_energy_atom_equality D p q (fun n=>(solutionEnergy (Z n))⁻¹)
      hp0 hq0 hs hst Z A.energyV A.energyU A.weakEnergyV A.weakEnergyU F hμa hνa
      ha hr hball hsep (G.circle_bounded hF hr hball hSF)
    constructor
    · exact scaled_power_atom_le_peak_source D (fun n=>(Z n).v) (fun n=>(Z n).continuous_v)
        (fun n=>(Z n).positive_v) p (fun n=>(solutionEnergy (Z n))⁻¹) hp0 (fun n=>(hs n).le)
        hv A.energyV A.sourceV A.weakEnergyV A.weakV F hμa hαa ha hr hball hsep
    · rw [heq]
      exact scaled_power_atom_le_peak_source D (fun n=>(Z n).u) (fun n=>(Z n).continuous_u)
        (fun n=>(Z n).positive_u) q (fun n=>(solutionEnergy (Z n))⁻¹) hq0 (fun n=>(hs n).le)
        hu A.energyU A.sourceU A.weakEnergyU A.weakU F hνa hβa ha hr hball hsep
  obtain ⟨a,ha,hα,hβ⟩ := finite_atomic_positive_common_sources A.energyV A.sourceV A.sourceU F hμa
    (by rw [hmass]; norm_num) hM (fun a ha=>(hweight a ha).1) (fun a ha=>(hweight a ha).2)
  have hzero := inverse_energy_atomic_products_zero D hg p q hp hq Z hPE F hF _ _ G a ha
  exact (mul_pos hα hβ).ne' hzero

end PlanarArxiv.Concentration
