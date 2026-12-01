import PaperMulticoreEnergyData
import PaperAtomicGreenConvergence
import LinearDirichletData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE MeasureTheory
open scoped Topology NNReal ENNReal BigOperators BoundedContinuousFunction
namespace PlanarArxiv.RobinGap
open Concentration Multicore PlanarPDE.CommonConcentration RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

def equalDiracMasses {D:Domain} (F:Finset (closure D.region)):FiniteMeasure (closure D.region):=
  ∑a∈F,Real.toNNReal atomMass • (diracProba a).toFiniteMeasure

theorem equalDiracMasses_measure {D:Domain} (F:Finset (closure D.region)):
    (equalDiracMasses F:Measure (closure D.region))=∑a∈F,ENNReal.ofReal atomMass • Measure.dirac a:=by
  unfold equalDiracMasses
  rw [FiniteMeasure.toMeasure_sum]
  rfl

theorem finite_mass_of_plane_tests {D:Domain} (F:Finset (closure D.region))
    {w:ℕ→E→ℝ} (hw:∀n,ContinuousOn (w n) (closure D.region)) (hpos:∀n,∀x∈D.region,0<w n x)
    {b t:ℕ→ℝ} (hb:∀n,0<b n) (ht:∀n,0 ≤ t n)
    (h:∀φ:E→ᵇℝ,Tendsto (fun n=>t n*(∫x in D.region,φ x*(w n x)^(b n))) atTop
      (𝓝 (atomMass*∑a∈F,φ a))):
    Tendsto (fun n=>Real.toNNReal (t n) • domainPowerClosureFinite D (w n) (hw n) (b n) (hb n))
      atTop (𝓝 (equalDiracMasses F)):=by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let φ:=closedDatumExtension f
  have he (a:closure D.region):φ a=f a:=closedDatumExtension_apply _ _ a.property
  have hn (n:ℕ):(∫a,f a ∂(Real.toNNReal (t n) • domainPowerClosureFinite D (w n) (hw n) (b n) (hb n):Measure (closure D.region)))=
      t n*(∫y in D.region,φ y*(w n y)^(b n)):=by
    simp_rw [←he]
    rw [scaled_domain_power_integral D (hw n) (hpos n) (hb n) (ht n) φ]
    simp only [smul_eq_mul]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun _=>mul_comm _ _
  have hμ:=integral_finite_atomic _ F (fun _=>atomMass) (fun _ _=>atomMass_pos.le) (equalDiracMasses_measure F) f
  simp only [smul_eq_mul,←Finset.mul_sum] at hμ
  simpa only [FiniteMeasure.toMeasure_smul,hn,hμ,he] using! h φ

theorem energy_atoms_at_centers {D:Domain} {p q:ℕ→ℝ} (hp:∀n,0<p n) (hq:∀n,0<q n)
    (Z:∀n,Solution D (p n) (q n)) {k:ℕ} (a:Fin k↪closure D.region) (ha:∀i,(a i:E)∈D.region)
    (h:∀φ:E→ᵇℝ,
      Tendsto (fun n=>P (p n) (q n)*(∫x in D.region,φ x*((Z n).v x)^(p n+1))) atTop
        (𝓝 (atomMass*∑i,φ (a i))) ∧
      Tendsto (fun n=>P (p n) (q n)*(∫x in D.region,φ x*((Z n).u x)^(q n+1))) atTop
        (𝓝 (atomMass*∑i,φ (a i)))):
    ∃A:EnergyAtoms D p q hp hq Z,A.points=Finset.univ.map a ∧
      (∀z∈A.points,A.weightU z=atomMass ∧ A.weightV z=atomMass):=by
  classical
  let F:=Finset.univ.map a
  have hP n:0 ≤ P (p n) (q n):=by unfold P;positivity [hp n,hq n]
  let μ:=equalDiracMasses F
  refine ⟨{
    points:=F,inside:=?_,weightV:=fun _=>atomMass,weightU:=fun _=>atomMass,
    positiveV:=fun _ _=>atomMass_pos,positiveU:=fun _ _=>atomMass_pos,
    measureV:=μ,measureU:=μ,atomicV:=equalDiracMasses_measure F,atomicU:=equalDiracMasses_measure F,
    limitV:=?_,limitU:=?_},rfl,fun _ _=>⟨rfl,rfl⟩⟩
  · intro z hz
    obtain ⟨i,_,rfl⟩:=Finset.mem_map.mp hz
    exact ha i
  · apply finite_mass_of_plane_tests F (fun n=>(Z n).continuous_v) (fun n=>(Z n).positive_v) _ hP
    intro φ
    simpa only [F,Finset.sum_map] using (h φ).1
  · apply finite_mass_of_plane_tests F (fun n=>(Z n).continuous_u) (fun n=>(Z n).positive_u) _ hP
    intro φ
    simpa only [F,Finset.sum_map] using (h φ).2

end PlanarArxiv.RobinGap
