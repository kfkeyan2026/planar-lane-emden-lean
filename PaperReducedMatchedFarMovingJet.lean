import ReducedMatchedFarMovingJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import ReducedMovingFirstJetSub
import PaperReducedMatchedHarmonicMovingJet

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter InnerProductSpace RadialShooting Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.Matching
namespace PlanarArxiv.Construction
open Geometric ProjectionCell Transport ReducedEquations ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The same actual far projection remainder has four genuinely moving
first-jet quantities, with a common exponentially small bound. -/
theorem uniform_matched_far_remainder_moving_jet_bound
    {Ω:Set Plane} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u E M B d R r:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hE:0≤E) (hM:0≤M) (hB:0≤B) (hd:0<d) (hr:0<r) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀hp:1<p,∀hq:1<κ*p,∀n:ℕ,∀z:(Fin n→Plane)→Fin n→ℝ×ℝ,∀ξ:Fin n→Plane,
      DifferentiableAt ℝ z ξ → ∀j:Fin n,
      |(z ξ j).1|≤E → physicalMatchingS p κ z j ξ∈Icc l u →
      ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤M →
      ∀v:Fin n→Plane,‖v‖≤1 → ball (ξ j) d⊆Ω → ∀RU RV:ℝ→Plane→ℝ,
      (∀ᶠt in 𝓝 (0:ℝ),ContinuousOn (RU t) (closure Ω) ∧ ContinuousOn (RV t) (closure Ω) ∧
        HarmonicOnNhd (RU t) Ω ∧ HarmonicOnNhd (RV t) Ω ∧
        EqOn (RU t) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
          (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
        EqOn (RV t) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
          (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω)) →
      ∀x:Plane,ball x r⊆Ω → d≤‖x-ξ j‖ → ‖x-ξ j‖≤R → ∀W:Plane,‖W‖≤B →
      let FU:=fun (t:ℝ) y=>physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j) y-RU t y
      let FV:=fun (t:ℝ) y=>physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j) y-RV t y
      let ru:=fun t:ℝ=>FU t (x+t • W)
      let rv:=fun t:ℝ=>FV t (x+t • W)
      let gu:=fun t:ℝ=>fderiv ℝ (FU t) (x+t • W)
      let gv:=fun t:ℝ=>fderiv ℝ (FV t) (x+t • W)
      HasDerivAt ru (deriv ru 0) 0 ∧ HasDerivAt rv (deriv rv 0) 0 ∧
      HasDerivAt gu (deriv gu 0) 0 ∧ HasDerivAt gv (deriv gv 0) 0 ∧
      |ru 0|+‖gu 0‖+|deriv ru 0|+‖deriv gu 0‖+
        |rv 0|+‖gv 0‖+|deriv rv 0|+‖deriv gv 0‖≤C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₀,A,hP₀,hA,hraw⟩:=uniform_matched_tail_moving_jet_bound (R:=R) hJ hk₀ hk hm hE hM hB hd
  obtain ⟨P₁,C₁,_hP₁,hC₁,hharm⟩:=uniform_matched_harmonic_moving_jet_bound hΩ hb hgraph hJ hk₀ hk hm hE hM hB hd hr
  refine ⟨max P₀ (max P₁ (max 3 (3/k₀))),A+C₁,hP₀.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ hp hq n z ξ hz j hell hs hvel v hv hball RU RV hR x hxball hdx hxR W hW FU FV ru rv gu gv
  have hp₀:P₀≤p:=(le_max_left P₀ _).trans hpP
  have hp₁:P₁≤p:=(le_max_left P₁ _).trans ((le_max_right P₀ _).trans hpP)
  have hpmax:max 3 (3/k₀)≤p:=(le_max_right P₁ _).trans ((le_max_right P₀ _).trans hpP)
  have hp2:2 < p:=lt_of_lt_of_le (by norm_num) ((le_max_left 3 (3/k₀)).trans hpmax)
  have hq2:2 < κ*p:=by
    have hh:3≤p*k₀:=(div_le_iff₀ hk₀).mp ((le_max_right 3 (3/k₀)).trans hpmax)
    have hkp:=mul_le_mul_of_nonneg_right hκ.1 (by linarith:0≤p)
    nlinarith
  let TU:=fun (t:ℝ) y=>physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
    (z (ξ+t • v) j).1 ((ξ+t • v) j) y
  let TV:=fun (t:ℝ) y=>physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
    (z (ξ+t • v) j).1 ((ξ+t • v) j) y
  let X:=fun t:ℝ=>x+t • W
  have htail:=hraw p κ hp₀ hκ hp hq n z ξ hz j hell hs hvel v hv x hdx hxR W hW
  have hH:=hharm p κ hp₁ hκ hp hq n z ξ hz j hell hs hvel v hv hball RU RV hR x hxball W hW
  have hx:x∈Ω:=hxball (mem_ball_self hr)
  have hXC:ContinuousAt X 0:=continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hXΩ:∀ᶠt in 𝓝 (0:ℝ),X t∈Ω:=hXC.eventually (by simpa [X] using hΩ.mem_nhds hx)
  have hpath:ContinuousAt (fun t:ℝ=>ξ+t • v) 0:=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hcoord:ContinuousAt (fun t:ℝ=>(ξ+t • v) j) 0:=
    (continuous_apply j).continuousAt.comp hpath
  have hsep:∀ᶠt in 𝓝 (0:ℝ),X t≠(ξ+t • v) j:=by
    have hc:ContinuousAt (fun t:ℝ=>‖X t-(ξ+t • v) j‖) 0:=
      (hXC.sub hcoord).norm
    have hpos:0<‖X 0-(ξ+(0:ℝ) • v) j‖:=by simpa [X] using hd.trans_le hdx
    filter_upwards [hc.eventually (Ioi_mem_nhds hpos)] with t ht
    exact sub_ne_zero.mp (norm_pos_iff.mp ht)
  have hregular:∀ᶠt in 𝓝 (0:ℝ),
      (DifferentiableAt ℝ (TU t) (X t) ∧ DifferentiableAt ℝ (RU t) (X t)) ∧
      (DifferentiableAt ℝ (TV t) (X t) ∧ DifferentiableAt ℝ (RV t) (X t)):=by
    filter_upwards [hR,hXΩ,hsep] with t ht htΩ htsep
    have hU:TU t=(fun y=>selectedTailAmplitude true p κ (p*concentrationRate κ+(z (ξ+t • v) j).1)*
        selectedOriginalTail true (p,(κ,massRatioParameter globalSolution κ+(z (ξ+t • v) j).2/p))
          (Real.exp (p*concentrationRate κ+(z (ξ+t • v) j).1)*‖y-(ξ+t • v) j‖)):=by
      funext y
      exact (matched_physical_tail_eq p κ (z (ξ+t • v) j).2 (z (ξ+t • v) j).1 hp hq ((ξ+t • v) j) y).1
    have hV:TV t=(fun y=>selectedTailAmplitude false p κ (p*concentrationRate κ+(z (ξ+t • v) j).1)*
        selectedOriginalTail false (p,(κ,massRatioParameter globalSolution κ+(z (ξ+t • v) j).2/p))
          (Real.exp (p*concentrationRate κ+(z (ξ+t • v) j).1)*‖y-(ξ+t • v) j‖)):=by
      funext y
      exact (matched_physical_tail_eq p κ (z (ξ+t • v) j).2 (z (ξ+t • v) j).1 hp hq ((ξ+t • v) j) y).2
    refine ⟨⟨?_,(ht.2.2.1 (X t) htΩ).1.differentiableAt (by norm_num)⟩,
      ⟨?_,(ht.2.2.2.1 (X t) htΩ).1.differentiableAt (by norm_num)⟩⟩
    · rw [hU]
      exact (selected_physical_tail_contDiffAt hp2 hq2 true _ _ _ _ htsep).differentiableAt (by norm_num)
    · rw [hV]
      exact (selected_physical_tail_contDiffAt hp2 hq2 false _ _ _ _ htsep).differentiableAt (by norm_num)
  have hU:=moving_first_jet_sub TU RU X htail.2.2.1 hH.1 htail.2.2.2.2.1 hH.2.2.1
    (hregular.mono (fun _ ht=>ht.1))
  have hV:=moving_first_jet_sub TV RV X htail.2.2.2.1 hH.2.1 htail.2.2.2.2.2.1 hH.2.2.2.1
    (hregular.mono (fun _ ht=>ht.2))
  refine ⟨hU.1,hV.1,hU.2.1,hV.2.1,?_⟩
  have hbnd:=add_le_add htail.2.2.2.2.2.2 hH.2.2.2.2
  have hu:=hU.2.2
  have hvv:=hV.2.2
  dsimp only [TU,TV,X,FU,FV,ru,rv,gu,gv] at hu hvv hbnd ⊢
  have heq:A*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p+
      C₁*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p=
      (A+C₁)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p:=by ring
  rw [heq] at hbnd
  linarith only [hu,hvv,hbnd]

end PlanarArxiv.Construction
