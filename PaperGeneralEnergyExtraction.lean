import PaperGeneralEnergyAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual PlanarPDE.AllPathSourceRobin
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

/-- One common further subsequence has a finite nonempty set of distinct
interior atoms, one shared energy measure, the strict single-atom threshold,
and Robin minimization for literal o(P^-2) excess energy. -/
def GeneralEnergySubsequenceConclusion (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (K:Set PlanarPDE.Plane) (p q:ℕ→ℝ) (Z:∀n,Solution D (p n) (q n))
    (j:ℕ→ℕ) : Prop :=
  ∃k:ℕ→ℕ,StrictMono k ∧ ∃L:ℝ,atomMass≤L ∧
    Tendsto (fun n=>P (p (j (k n))) (q (j (k n)))*solutionEnergy (Z (j (k n))))
      atTop (𝓝 L) ∧
    ∃hp:∀n,2≤p (j (k n)),∃hq:∀n,2≤q (j (k n)),∃A:AtomicEnergyData D K L,
      Tendsto (fun n=>Real.toNNReal (P (p (j (k n))) (q (j (k n)))) •
        domainPowerClosureFinite D (Z (j (k n))).v (Z (j (k n))).continuous_v
          (p (j (k n))+1) (by linarith [hp n])) atTop (𝓝 A.measureU) ∧
      Tendsto (fun n=>Real.toNNReal (P (p (j (k n))) (q (j (k n)))) •
        domainPowerClosureFinite D (Z (j (k n))).u (Z (j (k n))).continuous_u
          (q (j (k n))+1) (by linarith [hq n])) atTop (𝓝 A.measureU) ∧
      (limsup (fun n=>P (p n) (q n)*solutionEnergy (Z n)) atTop < 16*Real.pi*Real.exp 1 →
        ∃a:closure D.region,A.points={a} ∧ (a:PlanarPDE.Plane)∈K ∧
          DeGiorgi.smoothGradField (Perron.robinValue D hg) a=0) ∧
      (Asymptotics.IsLittleO atTop
        (fun n=>solutionEnergy (Z n)-minimumEnergy D (p n) (q n))
        (fun n=>(P (p n) (q n)^2)⁻¹) →
        A.points.card=1 ∧ ∀a∈A.points,
          IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg a))

theorem original_general_energy_extraction (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) :
    ∃K:Set PlanarPDE.Plane,IsCompact K ∧ K⊆D.region ∧
      ∀p q:ℕ→ℝ,Tendsto p atTop atTop → Tendsto q atTop atTop →
      ∀Z:∀n,Solution D (p n) (q n),
      (∃B:ℝ,∀n,P (p n) (q n)*solutionEnergy (Z n)≤B) →
      ∀j:ℕ→ℕ,StrictMono j → GeneralEnergySubsequenceConclusion D hg K p q Z j := by
  obtain ⟨K,hK,hKD,hbase⟩:=original_energy_source_robin_extraction D hg
  refine ⟨K,hK,hKD,?_⟩
  intro p q hpt hqt Z hbounded j hj
  obtain ⟨k,hk,L,hL,hEt,hp,hq,A,hμ,hν,α,β,hC⟩:=hbase p q hpt hqt Z hbounded j hj
  obtain ⟨B,hB⟩:=hbounded
  have hJ:StrictMono (j∘k):=hj.comp hk
  have hG:=general_energy_atom_conclusion D hg hconn A
    (fun n=>p (j (k n))) (fun n=>q (j (k n)))
    (fun n=>by linarith [hp n]) (fun n=>by linarith [hq n])
    (hpt.comp hJ.tendsto_atTop) (hqt.comp hJ.tendsto_atTop)
    (fun n=>Z (j (k n))) hEt hμ hν α β hC
  refine ⟨k,hk,L,hL,hEt,hp,hq,A,hG.common_measure ▸ hμ,hν,?_,?_⟩
  · intro hlim
    have hLt:L < 16*Real.pi*Real.exp 1 :=
      subsequence_limit_lt_of_limsup_lt hB hJ hEt hlim
    obtain ⟨a,hF,haK,_hU,_hV,_hL⟩:=atomic_energy_singleton_below_threshold D A hLt
    exact ⟨a,hF,haK,hG.single_critical a hF⟩
  · intro hsmall
    have hE:=near_minimum_energy_scaled_tendsto D hg hconn p q hpt hqt Z hsmall
    have hLe:L=atomMass:=tendsto_nhds_unique hEt (hE.comp hJ.tendsto_atTop)
    have hLt:L < 16*Real.pi*Real.exp 1 := by
      rw [hLe]
      unfold atomMass
      nlinarith [Real.pi_pos,Real.exp_pos 1,mul_pos Real.pi_pos (Real.exp_pos 1)]
    obtain ⟨a,hF,_haK,_hU,_hV,_hL⟩:=atomic_energy_singleton_below_threshold D A hLt
    refine ⟨by rw [hF];simp,?_⟩
    exact hG.minimum (hsmall.comp_tendsto hJ.tendsto_atTop)

end PlanarArxiv.Concentration
