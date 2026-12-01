import ReducedQuantitativeHarmonicMovingJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedActualHarmonicMovingJet
import PaperTransportQuantitativeHarmonicC1
import PaperReducedHarmonicFirstJetTaylor

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter InnerProductSpace Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
open Transport ProjectionCell ProjectionSpatial ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual harmonic boundary remainder has all four small moving
first-jet quantities. Both moving derivatives are genuine, and the base
Hessian needed for the gradient chain rule is derived from harmonicity. -/
theorem uniform_actual_harmonic_moving_jet_bound
    {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u d M r:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hd:0<d) (hM:0≤M) (hr:0<r) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ s ell:ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤M →
      ∀b:Bool,∀L σ:ℝ→ℝ,∀ξ:ℝ→E,∀L' σ':ℝ,∀ξ':E,
      L 0=p*concentrationRate κ+ell → σ 0=s →
      HasDerivAt L L' 0 → HasDerivAt σ σ' 0 → HasDerivAt ξ ξ' 0 →
      ball (ξ 0) d⊆Ω → ∀H:ℝ→E→ℝ,
      (∀ᶠt in 𝓝 (0:ℝ),ContinuousOn (H t) (closure Ω) ∧ HarmonicOnNhd (H t) Ω ∧
        EqOn (H t) (fun x=>selectedTailAmplitude b p κ (L t)*
          selectedOriginalTail b (p,(κ,σ t)) (Real.exp (L t)*‖x-ξ t‖)) (frontier Ω)) →
      ∀X:ℝ→E,∀w:E,HasDerivAt X w 0 → ball (X 0) r⊆Ω →
        HasDerivAt (fun t=>H t (X t)) (deriv (fun t=>H t (X t)) 0) 0 ∧
        HasDerivAt (fun t=>fderiv ℝ (H t) (X t))
          (deriv (fun t=>fderiv ℝ (H t) (X t)) 0) 0 ∧
        |H 0 (X 0)|+‖fderiv ℝ (H 0) (X 0)‖+
          |deriv (fun t=>H t (X t)) 0|+‖deriv (fun t=>fderiv ℝ (H t) (X t)) 0‖≤
          C*(1+|L'|+‖ξ'‖+|σ'|+‖w‖)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₀,A,hP₀,hA,hquant⟩ := uniform_actual_harmonic_transport_C1_bound hΩ hb hgraph hJ hk₀ hk hm hd hM
  obtain ⟨P₁,_C₁,_hP₁,_hC₁,hmove⟩ := uniform_actual_harmonic_moving_first_jet hΩ hb hgraph hJ hk₀ hk hm
  obtain ⟨B,hB,hbase⟩ := harmonic_interior_two_jets hr
  have hlo : 0<k₀/(2*(1+k₁)) := by have hh:=hk₀.trans_le hk; positivity
  obtain ⟨P₂,_hP₂,hscale⟩ := uniform_physical_scale_small («E»:=M) hlo (show 0<d/8 by positivity)
  let C:=A*(3+B)
  refine ⟨max P₀ (max P₁ (max P₂ 1)),C,hP₀.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ s ell hp hκ hs hell b L σ ξ L' σ' ξ' hL0 hs0 hL hσ hξ hball H hH X w hX hxball
  have hp₀ := (le_max_left P₀ _).trans hp
  have hp₁ := (le_max_left P₁ _).trans ((le_max_right P₀ _).trans hp)
  have hrest := (le_max_right P₁ _).trans ((le_max_right P₀ _).trans hp)
  have hp₂ := (le_max_left P₂ 1).trans hrest
  have hp0 : 0<p := zero_lt_one.trans_le ((le_max_right P₂ 1).trans hrest)
  obtain ⟨_,hlam,_⟩ := concentrationRate_compact_bounds hk₀ hκ
  have hδ : Real.exp (-L 0)<d/4 := by
    have hh := (hscale p (concentrationRate κ) ell hp₂ hlam hell).2
    rw [hL0]
    linarith
  obtain ⟨HD,_hHD,hFixed,hDsmall,hBase,_hMoving⟩ :=
    hquant p κ s ell hp₀ hκ hs hell b L σ ξ L' σ' ξ' hL0 hs0 hL hσ hξ hball H hH
  obtain ⟨HD₀,_hw,_ht,_hReg,_hbc,_hbound,hFixed₀,hMoving₀⟩ :=
    hmove p κ s hp₁ hκ hs b L σ ξ L' σ' ξ' d hd hs0 hL hσ hξ hball hδ H hH
  have hx : X 0∈Ω := hxball (mem_ball_self hr)
  have hEq : EqOn HD₀ HD (closure Ω) := by
    intro y hy
    exact (hFixed₀ y hy).1.unique (hFixed y hy).1
  have hEqD : fderiv ℝ HD₀ (X 0)=fderiv ℝ HD (X 0) :=
    Filter.EventuallyEq.fderiv_eq (hEq.eventuallyEq_of_mem
      (mem_of_superset (hΩ.mem_nhds hx) subset_closure))
  have hder := hMoving₀ X w hX hx
  have hnh : closure Ω∈𝓝 (X 0) := mem_of_superset (hΩ.mem_nhds hx) subset_closure
  have hd := hDsmall (X 0) (subset_closure hx)
  have hh := hBase (X 0) (subset_closure hx)
  rw [fderivWithin_of_mem_nhds hnh] at hd hh
  let e:ℝ:=(Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  let vel:ℝ:=|L'|+‖ξ'‖+|σ'|
  have he : 0≤e := by dsimp [e]; positivity
  have hvel : 0≤vel := by dsimp [vel]; positivity
  have hd' : |HD (X 0)|+‖fderiv ℝ HD (X 0)‖≤A*vel*e := by convert hd using 1; dsimp [e,vel]; ring
  have hh' : |H 0 (X 0)|+‖fderiv ℝ (H 0) (X 0)‖≤A*e := by convert hh using 1; dsimp [e]; ring
  have hval : ∀y∈Ω,|H 0 y|≤A*e := by
    intro y hy
    have hh:=hBase y (subset_closure hy)
    have hv : |H 0 y|≤A*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p :=
      (le_add_of_nonneg_right (norm_nonneg _)).trans hh
    simpa only [e,mul_div_assoc] using hv
  have hj := (hbase Ω (H 0) (A*e) (by positivity) hH.self_of_nhds.2.1 hval (X 0) hxball).2 2 (by norm_num)
  have hj' : ‖fderiv ℝ (fderiv ℝ (H 0)) (X 0)‖≤B*A*e := by
    simpa only [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,mul_assoc] using hj
  refine ⟨hder.1.differentiableAt.hasDerivAt,hder.2.differentiableAt.hasDerivAt,?_⟩
  rw [hder.1.deriv,hder.2.deriv,hEq (subset_closure hx),hEqD,fderivWithin_of_mem_nhds hnh]
  have ha:=abs_add_le (HD (X 0)) (fderiv ℝ (H 0) (X 0) w)
  have hn:=norm_add_le (fderiv ℝ HD (X 0)) (fderiv ℝ (fderiv ℝ (H 0)) (X 0) w)
  have hvb:=((fderiv ℝ (H 0) (X 0)).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (abs_nonneg _)).trans hh') (norm_nonneg w))
  have hgb:=((fderiv ℝ (fderiv ℝ (H 0)) (X 0)).le_opNorm w).trans
    (mul_le_mul_of_nonneg_right hj' (norm_nonneg w))
  simp only [Real.norm_eq_abs] at hvb
  have hout : |H 0 (X 0)|+‖fderiv ℝ (H 0) (X 0)‖+
      |HD (X 0)+fderiv ℝ (H 0) (X 0) w|+
      ‖fderiv ℝ HD (X 0)+fderiv ℝ (fderiv ℝ (H 0)) (X 0) w‖≤C*(1+vel+‖w‖)*e := by
    dsimp [C]
    nlinarith [mul_nonneg hA.le he,mul_nonneg hB.le (mul_nonneg hA.le he),
      mul_nonneg hvel (mul_nonneg hA.le he),mul_nonneg hB.le (mul_nonneg hvel (mul_nonneg hA.le he)),
      mul_nonneg (norm_nonneg w) (mul_nonneg hA.le he)]
  convert hout using 1; dsimp [vel,e]; ring

end PlanarArxiv.Construction
