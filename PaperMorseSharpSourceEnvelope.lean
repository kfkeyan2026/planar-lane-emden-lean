import PaperMorseSharpWeightedMass
import PaperResidualGlobalPotential
import PaperResidualExteriorUniformRemainder
import LinearSourceEnvelope
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators NNReal ENNReal BoundedContinuousFunction
namespace PlanarArxiv.Construction
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ProjectedLinear RadialPower.LinearInverse
open RadialPower.ProjectionCell RadialPower.Residual
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual sharp spectral sources have uniformly bounded total variation
and vanish outside every fixed neighborhood of the limiting centers. -/
theorem actual_sharp_source_envelope {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα:0<α) (hα1:α<1)
    {k₀ k₁ ρ H Cg Cr m l u σ η MZ:ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ ≤ m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr) (hη:0<η) (hMZ:0<MZ) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (d:ℕ→ActualLinearBackground ho hb hg k₀ k₁ ρ H Cg Cr m K)
    (hp:Tendsto (fun n=>(d n).p) atTop atTop)
    (a:Fin N→E) (hξ:∀i,Tendsto (fun n=>(d n).ξ i) atTop (𝓝 (a i)))
    (z:ℕ→(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))
    (hz:∀n,‖z n‖≤MZ*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η)
    (side:Bool) (w:ℕ→E→ℝ) {M:ℝ} (hM:0≤M)
    (hwc:∀n,ContinuousOn (w n) (closure Ω))
    (hwb:∀n,∀x∈closure Ω,|w n x|≤M)
    (lam:ℕ→ℝ) (hlam:∀n,|lam n|≤1) :
    let q:=fun n=>if side then (d n).sharpPotentialU (z n) else (d n).sharpPotentialV (z n)
    let f:=fun n x=>lam n*(q n x*w n x)
    (∀n,ContinuousOn (f n) (closure Ω)) ∧
    (∀n,MemLp (f n) ∞ (volume.restrict Ω)) ∧
    (∃D:ℝ,0≤D ∧∀n,(∫x in Ω,|f n x|)≤D) ∧
    ∀r:ℝ,0<r→Tendsto (fun n=>(eLpNorm (f n) ∞
      (volume.restrict (Ω\⋃i,ball (a i) r))).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n=>∫x in Ω\⋃i,ball (a i) r,|f n x|) atTop (𝓝 0) := by
  intro q f
  have hfc(n:ℕ):ContinuousOn (f n) (closure Ω):=by
    cases side
    · exact (((d n).sharpPotentialV_continuous (z n)).mul (hwc n)).const_mul _
    · exact (((d n).sharpPotentialU_continuous (z n)).mul (hwc n)).const_mul _
  refine ⟨hfc,?_⟩
  obtain ⟨P,C,_hP,hC,hpot⟩:=uniform_actual_global_potential (n:=N) ho hb hg
    hJ hk₀ hk (by linarith) hρ hH hCg hCr
  obtain ⟨Q,_hQ,hout⟩:=uniform_actual_exterior_remainder (n:=N) (M:=0)
    ho hb hg hholder hα hα1 hJ hk₀ hk (by linarith) hρ hH le_rfl hK hinside
  obtain ⟨T,B,_hT,hB,hdiff⟩:=actual_sharp_potential_difference ho hb hg hholder hα hα1
    hJ hk₀ hk (by linarith) hm hρ hH hCg hCr hη hMZ hK hinside
  let err:=fun n=>(d n).p*(Real.exp (-((d n).p*concentrationRate (d n).κ)))^η
  have herr:Tendsto err atTop (𝓝 0):=concentration_error_times_p_tendsto
    hk₀ hk hη _ _ hp (fun n=>(d n).hκ)
  apply source_envelope_bounds (m:=m) ho.measurableSet hb (by linarith) hσ
    (show 0≤M*C+1 by positivity) (fun n i=>(d n).cellScale i)
    (fun n i=>(d n).cellScale_pos i)
    (fun i=>ActualLinearBackground.cellScale_tendsto hk₀ d hp i)
    (fun n=>(d n).ξ) a hξ
    (a:=fun n=>M*B*err n) (r:=fun n=>M*Real.exp (-(d n).p))
    (fun n=>by have :=(d n).hp; dsimp [err]; positivity)
    (fun n=>by positivity)
    (by simpa only [mul_zero] using herr.const_mul (M*B))
    (by simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)).const_mul M) hfc
  filter_upwards [hp.eventually_ge_atTop (max P (max Q T))] with n hn x hx
  have hnP:P≤(d n).p:=(le_max_left _ _).trans hn
  have hnQ:Q≤(d n).p:=(le_max_left Q T).trans ((le_max_right _ _).trans hn)
  have hnT:T≤(d n).p:=(le_max_right Q T).trans ((le_max_right _ _).trans hn)
  have hpn:=(hpot (d n).p (d n).κ hnP (d n).hκ).2.2
    (d n).hp (d n).hq (d n).ξ (d n).z (d n).hz (d n).RU (d n).RV
    (d n).hspec (d n).hmatch (d n).herr (d n).hrem x hx
  have he:=((hout (d n).p (d n).κ hnQ (d n).hκ).2.2
    (d n).hp (d n).hq (d n).ξ (d n).hξ (d n).z (d n).RU (d n).RV
    (d n).hz (d n).hspec).2.2.2 x
  have he':projectedExteriorRemainder ho hb hg (d n).p (d n).κ ρ (d n).hp (d n).hq
      (d n).ξ (d n).z (d n).RU (d n).RV x≤Real.exp (-(d n).p):=by
    simpa only [Real.rpow_zero,one_mul] using he.2.1
  have hs:(d n).potentialU x+(d n).potentialV x≤
      C*(∑i,potentialBubbleTail m ((d n).cellScale i) ((d n).ξ i) x)+Real.exp (-(d n).p):=
    hpn.trans (add_le_add le_rfl he')
  have hd:|q n x-(if side then (d n).potentialU x else (d n).potentialV x)|≤
      B*err n*residualWeight σ (fun i=>(d n).cellScale i) (d n).ξ x:=by
    have hh:=(hdiff (d n) hnT (z n) (hz n)).1 x hx
    cases side
    · simpa only [q,err,ActualLinearBackground.cellScale,Bool.false_eq_true,ite_false,mul_assoc]
        using (le_add_of_nonneg_left (abs_nonneg _)).trans hh
    · simpa only [q,err,ActualLinearBackground.cellScale,ite_true,mul_assoc]
        using (le_add_of_nonneg_right (abs_nonneg _)).trans hh
  have hq:|q n x|≤(d n).potentialU x+(d n).potentialV x+
      B*err n*residualWeight σ (fun i=>(d n).cellScale i) (d n).ξ x:=by
    have hnn:=(d n).potentials_nonnegative (subset_closure hx)
    have htri:=abs_add_le (q n x-(if side then (d n).potentialU x else (d n).potentialV x))
      (if side then (d n).potentialU x else (d n).potentialV x)
    rw [sub_add_cancel] at htri
    cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true,
      abs_of_nonneg hnn.1,abs_of_nonneg hnn.2] at htri hd <;> linarith
  have htail:0≤∑i,potentialBubbleTail m ((d n).cellScale i) ((d n).ξ i) x:=
    Finset.sum_nonneg fun i _=>by
      have :=(d n).cellScale_pos i
      dsimp [potentialBubbleTail]
      positivity
  have hab:|f n x|≤M*|q n x|:=by
    dsimp only [f]
    rw [abs_mul,abs_mul]
    calc
      |lam n| *(|q n x| *|w n x|)≤1*(|q n x| *M):=
        mul_le_mul (hlam n) (mul_le_mul_of_nonneg_left (hwb n x (subset_closure hx))
          (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      _=M*|q n x|:=by ring
  have hqm:=mul_le_mul_of_nonneg_left hq hM
  have hsm:=mul_le_mul_of_nonneg_left hs hM
  change |f n x|≤(M*C+1)*(∑i,potentialBubbleTail m ((d n).cellScale i) ((d n).ξ i) x)+
    M*B*err n*residualWeight σ (fun i=>(d n).cellScale i) (d n).ξ x+
    M*Real.exp (-(d n).p)
  nlinarith

end PlanarArxiv.Construction
