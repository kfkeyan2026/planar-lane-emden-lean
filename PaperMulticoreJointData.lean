import PaperMulticoreActualC2Compactness
import PaperMulticoreParameterCompactness
import PaperMulticoreSourceSubsequence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

def peakB {D : Domain} {p q : ℕ → ℝ} (Z : ∀ n,Solution D (p n) (q n))
    (ξ : ℕ → Plane) (n : ℕ) : ℝ := (Z n).v (ξ n)
def peakA {D : Domain} {p q : ℕ → ℝ} (Z : ∀ n,Solution D (p n) (q n))
    (ξ : ℕ → Plane) (n : ℕ) : ℝ := (q n/p n)^(1/(q n+1))*(peakB Z ξ n)^((p n+1)/(q n+1))
def peakScale {D : Domain} {p q : ℕ → ℝ} (Z : ∀ n,Solution D (p n) (q n))
    (ξ : ℕ → Plane) (n : ℕ) : ℝ := Real.sqrt (peakA Z ξ n/(q n*(peakB Z ξ n)^(p n)))
def peakNormalizedU {D : Domain} {p q : ℕ → ℝ} (Z : ∀ n,Solution D (p n) (q n))
    (ξ : ℕ → Plane) (n : ℕ) (y : Plane) : ℝ := q n*((Z n).u (ξ n+peakScale Z ξ n • y)/peakA Z ξ n-1)
def peakNormalizedV {D : Domain} {p q : ℕ → ℝ} (Z : ∀ n,Solution D (p n) (q n))
    (ξ : ℕ → Plane) (n : ℕ) (y : Plane) : ℝ := p n*((Z n).v (ξ n+peakScale Z ξ n • y)/peakB Z ξ n-1)

/-- All objects lie on a single further subsequence of the given actual
solutions and maxima. This record is supplied by actual extraction; no
profile or tightness is a field of the original input. -/
structure JointPeakLimit (D : Domain)
    (hg : ∀ x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q : ℕ → ℝ) (hp : ∀ n,0<p n) (hq : ∀ n,0<q n)
    (Z : ∀ n,Solution D (p n) (q n)) (A : EnergyAtoms D p q hp hq Z)
    (ξ : ℕ → Plane) (k₀ k₁ : ℝ) where
  j : ℕ → ℕ
  strictMono : StrictMono j
  K : Set Plane
  compactK : IsCompact K
  insideK : K⊆D.region
  L : ℝ
  energy : AtomicEnergyData D K L
  points_eq : energy.points=A.points
  measureV_eq : energy.measureV=A.measureV
  measureU_eq : energy.measureU=A.measureU
  weights_eq : ∀ a∈A.points,energy.weightV a=A.weightV a ∧ energy.weightU a=A.weightU a
  sourceV : FiniteMeasure (closure D.region)
  sourceU : FiniteMeasure (closure D.region)
  source : SourceRobinConclusion D hg energy (p∘j) (q∘j) (fun n=>hp (j n)) (fun n=>hq (j n))
    (fun n=>Z (j n)) sourceV sourceU
  κ : ℝ
  ratio_mem : κ∈Icc k₀ k₁
  ratio_pos : 0<κ
  amplitudeU : ℝ
  amplitudeV : ℝ
  amplitudeU_pos : 0<amplitudeU
  amplitudeV_pos : 0<amplitudeV
  ratio_tendsto : Tendsto (fun n=>q (j n)/p (j n)) atTop (𝓝 κ)
  amplitudeU_tendsto : Tendsto (peakA Z ξ∘j) atTop (𝓝 amplitudeU)
  amplitudeV_tendsto : Tendsto (peakB Z ξ∘j) atTop (𝓝 amplitudeV)
  U : Plane → ℝ
  V : Plane → ℝ
  smoothU : ContDiff ℝ 2 U
  smoothV : ContDiff ℝ 2 V
  equationU : ∀ x,-Laplacian.laplacian U x=Real.exp (V x)
  equationV : ∀ x,-Laplacian.laplacian V x=Real.exp (U x)
  integrableU : Integrable (fun x=>Real.exp (U x))
  integrableV : Integrable (fun x=>Real.exp (V x))
  originV : V 0=0
  maximumV : ∀ x,V x≤0
  firstJets : ∀ T : ℝ,
    TendstoUniformlyOn (fun n=>peakNormalizedU Z ξ (j n)) U atTop (closedBall 0 T) ∧
    TendstoUniformlyOn (fun n=>peakNormalizedV Z ξ (j n)) V atTop (closedBall 0 T) ∧
    TendstoUniformlyOn (fun n=>fderiv ℝ (peakNormalizedU Z ξ (j n))) (fderiv ℝ U) atTop (closedBall 0 T) ∧
    TendstoUniformlyOn (fun n=>fderiv ℝ (peakNormalizedV Z ξ (j n))) (fderiv ℝ V) atTop (closedBall 0 T)
  secondJets : ∀ T > 0,
    TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 2 (peakNormalizedU Z ξ (j n))) (iteratedFDeriv ℝ 2 U) atTop (closedBall 0 T) ∧
    TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 2 (peakNormalizedV Z ξ (j n))) (iteratedFDeriv ℝ 2 V) atTop (closedBall 0 T)

end PlanarArxiv.Multicore
