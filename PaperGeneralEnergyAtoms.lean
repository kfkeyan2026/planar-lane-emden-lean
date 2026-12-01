import PaperGeneralEnergyPathHelpers

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.AllPathSourceRobin
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration

/-- Literal common energy atoms, Robin criticality at a singleton, and
global Robin minimization for every atom of a near-minimum path. -/
structure GeneralEnergyAtomConclusion (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {K:Set PlanarPDE.Plane} {L:ℝ} (A:AtomicEnergyData D K L)
    (p q:ℕ→ℝ) (Z:∀n,Solution D (p n) (q n)) : Prop where
  weights_equal : ∀a∈A.points,A.weightU a=A.weightV a
  common_measure : A.measureV=A.measureU
  single_critical : ∀a:closure D.region,A.points={a} →
    DeGiorgi.smoothGradField (Perron.robinValue D hg) a=0
  minimum : Asymptotics.IsLittleO atTop
    (fun n=>solutionEnergy (Z n)-minimumEnergy D (p n) (q n))
    (fun n=>(P (p n) (q n)^2)⁻¹) →
    ∀a∈A.points,IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a)

theorem general_energy_atom_conclusion (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) {K:Set PlanarPDE.Plane} {L:ℝ}
    (A:AtomicEnergyData D K L) (p q:ℕ→ℝ) (hp:∀n,0 < p n) (hq:∀n,0 < q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n))
    (hEt:Tendsto (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop (𝓝 L))
    (hμ:Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 A.measureV))
    (hν:Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 A.measureU))
    (α β:FiniteMeasure (closure D.region))
    (hC:SourceRobinConclusion D hg A p q hp hq Z α β) :
    GeneralEnergyAtomConclusion D hg A p q Z := by
  classical
  refine ⟨hC.weights_equal,?_,?_,?_⟩
  · apply FiniteMeasure.toMeasure_injective
    rw [A.atomicV,A.atomicU]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hC.weights_equal a ha]
  · intro a hF
    have ha:a∈A.points:=by rw [hF];simp
    have hpos:=mul_pos (hC.positive a ha).1 (hC.positive a ha).2
    have hh:=hC.balance a ha
    rw [hF,Finset.erase_singleton,Finset.sum_empty] at hh
    exact (smul_eq_zero.mp hh).resolve_left hpos.ne'
  · intro hsmall
    have hL:L=atomMass:=tendsto_nhds_unique hEt
      (near_minimum_energy_scaled_tendsto D hg hconn p q hpt hqt Z hsmall)
    have hthreshold:L < 16*Real.pi*Real.exp 1 := by
      rw [hL]
      unfold atomMass
      nlinarith [Real.pi_pos,Real.exp_pos 1,mul_pos Real.pi_pos (Real.exp_pos 1)]
    obtain ⟨a,hF,_haK,hU,hV,_hlower⟩:=atomic_energy_singleton_below_threshold D A hthreshold
    have heV:A.measureV=Real.toNNReal atomMass • (diracProba a).toFiniteMeasure := by
      apply FiniteMeasure.toMeasure_injective
      change (A.measureV:Measure (closure D.region))=ENNReal.ofReal atomMass • Measure.dirac a
      simpa only [hF,Finset.sum_singleton,hV,hL] using A.atomicV
    have heU:A.measureU=Real.toNNReal atomMass • (diracProba a).toFiniteMeasure := by
      apply FiniteMeasure.toMeasure_injective
      change (A.measureU:Measure (closure D.region))=ENNReal.ofReal atomMass • Measure.dirac a
      simpa only [hF,Finset.sum_singleton,hU,hL] using A.atomicU
    have hconc:EnergyConcentrationGerm D p q Z a :=
      PlanarPDE.RobinMinimum.energy_germ_of_scaled_finite_limits D p q hp hq Z a
        (heV ▸ hμ) (heU ▸ hν)
    have hh:=(near_minimum_every_concentration_point D hg hconn p q hpt hqt Z hsmall a hconc).2
    intro b hb
    have he:b=a:=by simpa only [hF,Finset.mem_singleton] using hb
    simpa only [he] using hh

end PlanarArxiv.Concentration
