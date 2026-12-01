import PaperRobinMinimumAttained
import PaperIdentificationQuantizedSubsequence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ENNReal
namespace PlanarArxiv.RobinGap
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open Concentration Multicore
local notation "Plane" => PlanarPDE.Plane

/-- A prescribed genuine least-energy sequence has a common extraction
with all finite-core estimates and a singleton at a global Robin minimum. -/
theorem ground_singleton_quantized_extraction (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) (p q:ℕ→ℝ)
    (hp:∀n,2≤p n)(hq:∀n,2≤q n)
    (hpt:Tendsto p atTop atTop)(hqt:Tendsto q atTop atTop)
    (W:∀n,Solution D (p n) (q n))(hleast:∀n,IsLeastEnergy (W n))
    {k₀ k₁:ℝ}(hk₀:0<k₀)(hratio:∀n,q n/p n∈Icc k₀ k₁):
    ∃j:ℕ→ℕ,StrictMono j ∧
      ∃G:QuantizedFiniteCores D hg (p∘j) (q∘j)
        (fun n=>lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (hp (j n)))
        (fun n=>lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (hq (j n)))
        (fun n=>W (j n)) k₀ k₁,
      ∃ζ:closure D.region,G.atoms.points={ζ} ∧ (ζ:Plane)∈D.region ∧
        IsLeast (Perron.robinValue D hg '' D.region) (Perron.robinValue D hg ζ):=by
  classical
  have hE:=least_energy_scaled_tendsto D hg hconn p q hpt hqt W hleast
  obtain ⟨B,hB⟩:=hE.bddAbove_range
  have hbound(n:ℕ):P (p n) (q n)*solutionEnergy (W n)≤B:=hB (mem_range_self n)
  obtain ⟨K,_hK,hKD,hextract⟩:=single_peak_original_extraction D hg
  have hsmall:atomMass<16*Real.pi*Real.exp 1:=by
    unfold atomMass
    nlinarith [Real.pi_pos,Real.exp_pos 1]
  obtain ⟨j,hj,hp',hq',ζ,hζ,hC⟩:=hextract p q hpt hqt W atomMass hE hsmall id strictMono_id
  have hmin:=least_energy_single_peak_robin_minimum D hg hconn ζ (hKD hζ)
    (p∘j) (q∘j) hp' hq' (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
    (fun n=>W (j n)) (fun n=>hleast (j n)) hC
  obtain ⟨k,hk,_hp,_hq,⟨G⟩⟩:=proposition_5_16_original D hg hconn p q hpt hqt W
    hk₀ hratio ⟨B,hbound⟩ j hj
  have he:G.atoms.measureV=Real.toNNReal atomMass • (diracProba ζ).toFiniteMeasure:=
    tendsto_nhds_unique G.atoms.limitV (hC.energyV.comp hk.tendsto_atTop)
  have hm: (∑a∈G.atoms.points,ENNReal.ofReal (G.atoms.weightV a) • Measure.dirac a)=
      ∑a∈({ζ}:Finset (closure D.region)),ENNReal.ofReal atomMass • Measure.dirac a:=by
    rw [←G.atoms.atomicV,Finset.sum_singleton]
    exact congrArg (fun μ:FiniteMeasure (closure D.region)=>(μ:Measure (closure D.region))) he
  have hpoints:G.atoms.points={ζ}:=
    (positive_finite_atomic_measure_unique G.atoms.positiveV
      (fun _ _=>atomMass_pos) hm).1
  exact ⟨j∘k,hj.comp hk,G,ζ,hpoints,hKD hζ,hmin⟩

end PlanarArxiv.RobinGap
