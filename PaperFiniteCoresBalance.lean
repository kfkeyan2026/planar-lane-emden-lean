import PaperMulticoreFixedSourceCoefficients
import PaperMulticoreOriginalEntry

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- The original energy-extraction data, without any additional blow-up
assumption, supply exactly the input atomic concentration of Lemma 5.15. -/
def AtomicEnergyData.toEnergyAtoms {D:Domain} {K:Set Plane} {L:ℝ}
    (A:AtomicEnergyData D K L) (hKD:K⊆D.region) (p q:ℕ→ℝ)
    (hp:∀n,0<p n) (hq:∀n,0<q n) (Z:∀n,Solution D (p n) (q n))
    (hμ:Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).v (Z n).continuous_v (p n+1) (by linarith [hp n])) atTop (𝓝 A.measureV))
    (hν:Tendsto (fun n=>Real.toNNReal (P (p n) (q n)) •
      domainPowerClosureFinite D (Z n).u (Z n).continuous_u (q n+1) (by linarith [hq n])) atTop (𝓝 A.measureU)) :
    EnergyAtoms D p q hp hq Z where
  points := A.points
  inside := fun a ha=>hKD (A.centers a ha)
  weightV := A.weightV
  weightU := A.weightU
  positiveV := fun a ha=>(by unfold atomMass; positivity : 0<atomMass).trans_le (A.lowerV a ha)
  positiveU := fun a ha=>(by unfold atomMass; positivity : 0<atomMass).trans_le (A.lowerU a ha)
  measureV := A.measureV
  measureU := A.measureU
  atomicV := A.atomicV
  atomicU := A.atomicU
  limitV := hμ
  limitU := hν

/-- Equal canonical source coefficients at all cores turn the actual
weighted Pohozaev balance into the unweighted Robin critical equation.
The compact ratio extraction is internal and leaves the given atoms and
the given source measures unchanged. -/
theorem actual_unweighted_core_balance (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn:IsPreconnected D.region)
    (p q:ℕ→ℝ) (hp:∀n,0<p n) (hq:∀n,0<q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) {k₀ k₁:ℝ} (hk₀:0<k₀)
    (hratio:∀n,q n/p n∈Icc k₀ k₁) (E:EnergyAtoms D p q hp hq Z)
    {K:Set Plane} {L:ℝ} (A:AtomicEnergyData D K L) (hpoints:E.points=A.points)
    (α β:FiniteMeasure (closure D.region)) (H:SourceRobinConclusion D hg A p q hp hq Z α β) :
    ∀a∈A.points,DeGiorgi.smoothGradField (Perron.robinValue D hg) a =
      (2:ℝ) • ∑b∈A.points.erase a,DeGiorgi.smoothGradField (fun x=>Perron.green D hg x b) a := by
  obtain ⟨κ,_hκ,j,hj,hκt⟩ := isCompact_Icc.tendsto_subseq (x:=fun n=>q n/p n) hratio
  have he := actual_source_atom_coefficients D hg hconn (p∘j) (q∘j)
    (fun n=>hp (j n)) (fun n=>hq (j n)) (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
    (fun n=>Z (j n)) hk₀ (fun n=>hratio (j n)) (E.subsequence j hj) hκt α β
    (H.weakV.comp hj.tendsto_atTop) (H.weakU.comp hj.tendsto_atTop)
  let c := 8*Real.pi*Real.exp (1/(1+κ))
  let d := 8*Real.pi*Real.exp (κ/(1+κ))
  have hc : 0<c := by dsimp [c]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have he' : ∀a∈A.points,(α:Measure (closure D.region)).real {a}=c ∧
      (β:Measure (closure D.region)).real {a}=d := by
    intro a ha
    exact he a (hpoints ▸ ha)
  intro a ha
  have hb := H.balance a ha
  rw [(he' a ha).1,(he' a ha).2] at hb
  have hsum : (∑b∈A.points.erase a,
      (c*(β:Measure (closure D.region)).real {b}+d*(α:Measure (closure D.region)).real {b}) •
        DeGiorgi.smoothGradField (fun x=>Perron.green D hg x b) a) =
      (c*d) • ((2:ℝ) • ∑b∈A.points.erase a,DeGiorgi.smoothGradField (fun x=>Perron.green D hg x b) a) := by
    rw [Finset.smul_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [(he' b (Finset.mem_of_mem_erase hb)).1,(he' b (Finset.mem_of_mem_erase hb)).2,smul_smul]
    congr 1
    ring
  rw [hsum] at hb
  have hh := congrArg (fun v:Plane=>(c*d)⁻¹ • v) hb
  simpa only [smul_smul,←mul_assoc,inv_mul_cancel₀ (mul_pos hc hd).ne',one_mul,one_smul] using hh

end PlanarArxiv.Multicore
