import PaperNonlinearNormalizedErrorSobolev
import NonlinearProfileIteratedJets
import NonlinearNormalizedSpatialSobolev
import NonlinearSpatialW22Algebra
import NonlinearExponentialSmallness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric MeasureTheory InnerProductSpace RadialShooting
open scoped Topology ContDiff ENNReal BigOperators
namespace PlanarArxiv.Construction
open LinearInverse Residual Residual.Spatial ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem uniform_actual_normalized_residual_w22 {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr R η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hR:0<R) (hη:0<η) (hη1:η≤1) (hηm:η ≤ m-2) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i,
      let L:=d.p*concentrationRate d.κ+(d.z i).1
      let δ:=Real.exp (-L)
      let A:=amplitudeU d.p (d.κ*d.p) L
      let B:=amplitudeV d.p (d.κ*d.p) L
      let ε:=Real.exp (-(d.p*concentrationRate d.κ))
      let eU:=fun y:E=>(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)
      let eV:=fun y:E=>(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)
      let sol:=matchedProfile d.p d.κ (d.z i).2 d.hp d.hq
      HasActualW22Bound (fun y=>powerSource d.p (sol.v ‖y‖+eV y)-powerSource d.p (sol.v ‖y‖))
        (ball (0:E) (2*R)) (C*ε^η) ∧
      HasActualW22Bound (fun y=>powerSource (d.κ*d.p) (sol.u ‖y‖+eU y)-powerSource (d.κ*d.p) (sol.u ‖y‖))
        (ball (0:E) (2*R)) (C*ε^η) := by
  obtain ⟨PE,CE,hPE,hCE,hError⟩ := uniform_normalized_background_error_C2_small
    hΩ hb hgraph hJ hk₀ hk hm hρ hH hCg hCr hinside hsep hR
  obtain ⟨PP,CP,hPP,hCP,hPower⟩ := uniform_normalized_spatial_w22_increment hJ hk₀ hm
    (H:=0) (by norm_num)
  obtain ⟨PS,hPS,hShift⟩ := hJ.uniform_shift hk₀ hk hH
  let D:=CE*(Real.exp H+1)
  have hD:0<D := by dsimp [D]; positivity
  obtain ⟨PT,hPT,hThreshold⟩ := actual_concentration_contraction_threshold
    (M:=D) (D:=0) (C₀:=1) hk₀ hk hη hD (by norm_num) (by norm_num)
  let MB:=(1+Real.exp u)*(2*R+5)
  let V:=(volume (ball (0:E) (2*R))).toReal^(1/2:ℝ)
  have hMB:0<MB := by dsimp [MB]; positivity
  have hV:0≤V := Real.rpow_nonneg ENNReal.toReal_nonneg _
  let C:=CP*D*(4*MB^2+16*MB+13)*V+1
  have hC:0<C := by dsimp [C]; positivity
  refine ⟨PE+PP+PS+PT+2,C,by positivity,hC,?_⟩
  intro d hp i L δ A B ε eU eV sol
  have hp1:1≤d.p := by linarith
  have hp0:0<d.p := by linarith
  have hrate:0≤concentrationRate d.κ :=
    (concentrationRate_compact_bounds hk₀ d.hκ).1.le.trans (concentrationRate_compact_bounds hk₀ d.hκ).2.1
  have heps:0<ε := Real.exp_pos _
  have heps1:ε≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hea:0<ε^η := Real.rpow_pos_of_pos heps _
  have hepsa:ε≤ε^η := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge heps heps1 hη1
  have hepsm:ε^(m-2)≤ε^η := Real.rpow_le_rpow_of_exponent_ge heps heps1 hηm
  have hdelta:δ≤Real.exp H*ε := by
    have hell := (abs_le.mp (d.hz i).1).1
    dsimp [δ,ε,L]
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hsize:CE*(δ+ε^(m-2))≤D*ε^η := by
    have hh := mul_le_mul_of_nonneg_left hepsa (Real.exp_pos H).le
    dsimp [D]
    nlinarith only [mul_le_mul_of_nonneg_left (hdelta.trans hh) hCE.le,
      mul_le_mul_of_nonneg_left hepsm hCE.le]
  have ha1:D*ε^η≤1 :=
    ((hThreshold d.p d.κ (by linarith) d.hκ).2.1).trans ((div_le_one hp0).mpr hp1)
  obtain ⟨heUC,heVC,hej⟩ := hError d (by linarith) i
  have herr (y:E) (hy:y∈ball (0:E) (2*R)) :
      (|eU y|≤D*ε^η ∧ ‖fderiv ℝ eU y‖≤D*ε^η ∧ ‖iteratedFDeriv ℝ 2 eU y‖≤D*ε^η) ∧
      (|eV y|≤D*ε^η ∧ ‖fderiv ℝ eV y‖≤D*ε^η ∧ ‖iteratedFDeriv ℝ 2 eV y‖≤D*ε^η) := by
    have hh := (hej y (ball_subset_closedBall hy)).trans hsize
    change |eU y|+|eV y|+‖fderiv ℝ eU y‖+‖fderiv ℝ eV y‖+
      ‖iteratedFDeriv ℝ 2 eU y‖+‖iteratedFDeriv ℝ 2 eV y‖≤D*ε^η at hh
    constructor <;> constructor <;> first
    | constructor <;> linarith [abs_nonneg (eU y),abs_nonneg (eV y),norm_nonneg (fderiv ℝ eU y),
        norm_nonneg (fderiv ℝ eV y),norm_nonneg (iteratedFDeriv ℝ 2 eU y),norm_nonneg (iteratedFDeriv ℝ 2 eV y)]
    | linarith [abs_nonneg (eU y),abs_nonneg (eV y),norm_nonneg (fderiv ℝ eU y),
        norm_nonneg (fderiv ℝ eV y),norm_nonneg (iteratedFDeriv ℝ 2 eU y),norm_nonneg (iteratedFDeriv ℝ 2 eV y)]
  have hHU : ContinuousOn (fun y=>iteratedFDeriv ℝ 2 eU y) (ball (0:E) (2*R)) := by
    intro y hy
    exact (((heUC y hy).contDiffAt (isOpen_ball.mem_nhds hy)).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  have hHV : ContinuousOn (fun y=>iteratedFDeriv ℝ 2 eV y) (ball (0:E) (2*R)) := by
    intro y hy
    exact (((heVC y hy).contDiffAt (isOpen_ball.mem_nhds hy)).continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨hUL,hUN⟩ := bounded_continuous_memLp_lpNorm_general isOpen_ball isBounded_ball hHU
    (mul_nonneg hD.le hea.le) (fun y hy=>(herr y hy).1.2.2)
  obtain ⟨hVL,hVN⟩ := bounded_continuous_memLp_lpNorm_general isOpen_ball isBounded_ball hHV
    (mul_nonneg hD.le hea.le) (fun y hy=>(herr y hy).2.2.2)
  have hshift := hShift d.p d.κ (d.z i).2 (by linarith) d.hκ (d.hz i).2
  obtain ⟨huC,hvC,_⟩ := finitePower_compact_planar_jets sol d.hp d.hq hshift.2 (by positivity : 0≤2*R)
  have hbase (y:E) (hy:y∈ball (0:E) (2*R)) :
      (‖fderiv ℝ (fun x:E=>sol.u ‖x‖) y‖≤MB ∧ ‖iteratedFDeriv ℝ 2 (fun x:E=>sol.u ‖x‖) y‖≤MB) ∧
      (‖fderiv ℝ (fun x:E=>sol.v ‖x‖) y‖≤MB ∧ ‖iteratedFDeriv ℝ 2 (fun x:E=>sol.v ‖x‖) y‖≤MB) := by
    have hyR:‖y‖≤2*R := (mem_ball_zero_iff.mp hy).le
    have h1 := finitePower_compact_iterated_jets sol d.hp d.hq hshift.2 (by positivity) hyR (n:=1) (by omega) (by omega)
    have h2 := finitePower_compact_iterated_jets sol d.hp d.hq hshift.2 (by positivity) hyR (n:=2) (by omega) (by omega)
    simp only [norm_iteratedFDeriv_one] at h1
    constructor <;> constructor <;> linarith [norm_nonneg (fderiv ℝ (fun x:E=>sol.u ‖x‖) y),
      norm_nonneg (fderiv ℝ (fun x:E=>sol.v ‖x‖) y),norm_nonneg (iteratedFDeriv ℝ 2 (fun x:E=>sol.u ‖x‖) y),
      norm_nonneg (iteratedFDeriv ℝ 2 (fun x:E=>sol.v ‖x‖) y)]
  obtain ⟨_,_,hPow⟩ := hPower d.p d.κ _ (by linarith) d.hκ hshift
  obtain ⟨hVb,hUb⟩ := hPow sol (ball 0 (2*R)) isOpen_ball isBounded_ball
    (fun y:E=>sol.v ‖y‖) eV (fun _=>0) (fun y:E=>sol.u ‖y‖) eU (fun _=>0) MB (D*ε^η)
    hMB.le (by positivity) ha1 hvC.contDiffOn heVC huC.contDiffOn heUC
    (fun _ _=>by simp) (fun _ _=>by simp)
    (fun y hy=>(hbase y hy).2) (fun y hy=>(hbase y hy).1)
    (fun y hy=>⟨(herr y hy).2.1,(herr y hy).2.2.1⟩)
    (fun y hy=>⟨(herr y hy).1.1,(herr y hy).1.2.1⟩) hVL hUL
  have hbound (t:ℝ) (ht:t≤D*ε^η*V) :
      CP*(4*t+D*ε^η*(4*MB^2+16*MB+9)*V)≤C*ε^η := by
    have hh := mul_le_mul_of_nonneg_left ht hCP.le
    dsimp [C]
    nlinarith only [hh,hea.le]
  exact ⟨hVb.mono (hbound _ hVN),hUb.mono (hbound _ hUN)⟩

end PlanarArxiv.Construction

