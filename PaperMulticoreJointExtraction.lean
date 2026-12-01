import PaperMulticoreJointData

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Actual source extraction, C² blow-up compactness and positive
normalization limits are retained on one common further subsequence.
The original given atoms and weights are explicitly identified. -/
theorem actual_v_peak_joint_limit (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x) (hconn : IsPreconnected D.region)
    (p q : ℕ→ℝ) (hp : ∀n,0<p n) (hq : ∀n,0<q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n)) {k₀ k₁ : ℝ} (hk₀ : 0<k₀)
    (hratio : ∀n,q n/p n∈Icc k₀ k₁) (A : EnergyAtoms D p q hp hq Z)
    {a : closure D.region} (ha : a∈A.points) {R : ℝ} (hR : 0<R)
    (hball : closedBall (a : Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a)
    (ξ : ℕ→Plane) (hξ : ∀n,ξ n∈closedBall (a : Plane) R)
    (hmax : ∀n,IsMaxOn (Z n).v (closedBall (a : Plane) R) (ξ n)) :
    Nonempty (JointPeakLimit D hg p q hp hq Z A ξ k₀ k₁) := by
  obtain ⟨K,L,j₀,hK,hKD,hj₀,E,hpoints,hEV,hEU,hweights,α,β,hsource⟩ :=
    A.source_robin_subsequence D hg p q hp hq hpt hqt Z
  let A' := A.subsequence j₀ hj₀
  obtain ⟨U,V,j₁,hj₁,hU,hV,hpu,hpv,hiU,hiV,hV0,hVmax,hlim,hlim2⟩ :=
    actual_v_peak_C2_subsequence D hg hconn (p∘j₀) (q∘j₀)
      (fun n=>hp (j₀ n)) (fun n=>hq (j₀ n)) (hpt.comp hj₀.tendsto_atTop)
      (hqt.comp hj₀.tendsto_atTop) (fun n=>Z (j₀ n)) hk₀ (fun n=>hratio (j₀ n))
      A' (show a∈A'.points from ha) hR hball (show ∀b∈A'.points,b≠a→R<dist b a from hsep)
      (ξ∘j₀) (fun n=>hξ (j₀ n)) (fun n=>hmax (j₀ n))
  let J := j₀∘j₁
  have hJ : StrictMono J := hj₀.comp hj₁
  have hlim' : ∀ T : ℝ,
      TendstoUniformlyOn (fun n=>peakNormalizedU Z ξ (J n)) U atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>peakNormalizedV Z ξ (J n)) V atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (peakNormalizedU Z ξ (J n))) (fderiv ℝ U) atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>fderiv ℝ (peakNormalizedV Z ξ (J n))) (fderiv ℝ V) atTop (closedBall 0 T) := hlim
  have hlim2' : ∀ T>0,
      TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 2 (peakNormalizedU Z ξ (J n))) (iteratedFDeriv ℝ 2 U) atTop (closedBall 0 T) ∧
      TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ 2 (peakNormalizedV Z ξ (J n))) (iteratedFDeriv ℝ 2 V) atTop (closedBall 0 T) := hlim2
  obtain ⟨c,M,hc,_hM,hbounds⟩ := actual_normalization_compact_parameters D hg hconn p q hp hq
    hpt hqt Z hk₀ hratio A ha hR hball hsep ξ hξ hmax
  change ∀ᶠ n in atTop,c≤peakA Z ξ n ∧ peakA Z ξ n≤M ∧ (1:ℝ)/2≤peakB Z ξ n ∧ peakB Z ξ n≤M at hbounds
  obtain ⟨AU,AV,κ,hAU,hAV,hκI,hκ,j₂,hj₂,hAUt,hAVt,hκt⟩ :=
    positive_parameter_subsequence hc hk₀ (hJ.tendsto_atTop.eventually hbounds) (fun n=>hratio (J n))
  let j := J∘j₂
  have hj : StrictMono j := hJ.comp hj₂
  refine ⟨{
    j := j
    strictMono := hj
    K := K
    compactK := hK
    insideK := hKD
    L := L
    energy := E
    points_eq := hpoints
    measureV_eq := hEV
    measureU_eq := hEU
    weights_eq := hweights
    sourceV := α
    sourceU := β
    source := hsource.subsequence (j₁∘j₂) (hj₁.comp hj₂)
    κ := κ
    ratio_mem := hκI
    ratio_pos := hκ
    amplitudeU := AU
    amplitudeV := AV
    amplitudeU_pos := hAU
    amplitudeV_pos := hAV
    ratio_tendsto := hκt
    amplitudeU_tendsto := hAUt
    amplitudeV_tendsto := hAVt
    U := U
    V := V
    smoothU := hU
    smoothV := hV
    equationU := hpu
    equationV := hpv
    integrableU := hiU
    integrableV := hiV
    originV := hV0
    maximumV := hVmax
    firstJets := ?_
    secondJets := ?_
  }⟩
  · intro T
    exact ⟨(hlim' T).1.seq_tendstoUniformlyOn j₂ hj₂.tendsto_atTop,
      (hlim' T).2.1.seq_tendstoUniformlyOn j₂ hj₂.tendsto_atTop,
      (hlim' T).2.2.1.seq_tendstoUniformlyOn j₂ hj₂.tendsto_atTop,
      (hlim' T).2.2.2.seq_tendstoUniformlyOn j₂ hj₂.tendsto_atTop⟩
  · intro T hT
    exact ⟨(hlim2' T hT).1.seq_tendstoUniformlyOn j₂ hj₂.tendsto_atTop,
      (hlim2' T hT).2.seq_tendstoUniformlyOn j₂ hj₂.tendsto_atTop⟩

end PlanarArxiv.Multicore
