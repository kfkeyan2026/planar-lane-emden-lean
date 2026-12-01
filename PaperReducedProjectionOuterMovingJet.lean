import ReducedProjectionOuterMovingJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedMatchedFarMovingJet
import PaperTransportActualFarTailIdentity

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
theorem uniform_matched_projection_outer_moving_jet_bound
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
      ∀v:Fin n→Plane,‖v‖≤1 → ball (ξ j) d⊆Ω → ∀RU RV:ℝ→Fin n→Plane→ℝ,
      (∀ᶠt in 𝓝 (0:ℝ),ContinuousOn (RU t j) (closure Ω) ∧ ContinuousOn (RV t j) (closure Ω) ∧
        HarmonicOnNhd (RU t j) Ω ∧ HarmonicOnNhd (RV t j) Ω ∧
        EqOn (RU t j) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
          (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
        EqOn (RV t j) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
          (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω)) →
      ∀x:Plane,ball x r⊆Ω → d≤‖x-ξ j‖ → ‖x-ξ j‖≤R → ∀W:Plane,‖W‖≤B →
      let FU:=fun (t:ℝ) y=>matchedProjectionU hΩ hb hgraph p κ hp hq
        (ξ+t • v) (z (ξ+t • v)) (RU t) j y-
        (2*Real.pi*amplitudeU p (κ*p) (p*concentrationRate κ+(z (ξ+t • v) j).1)*
          massA (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)/(κ*p))*
            canonicalGreen hΩ hb hgraph (y,(ξ+t • v) j)
      let FV:=fun (t:ℝ) y=>matchedProjectionV hΩ hb hgraph p κ hp hq
        (ξ+t • v) (z (ξ+t • v)) (RV t) j y-
        (2*Real.pi*amplitudeV p (κ*p) (p*concentrationRate κ+(z (ξ+t • v) j).1)*
          massB (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)/p)*
            canonicalGreen hΩ hb hgraph (y,(ξ+t • v) j)
      let ru:=fun t:ℝ=>FU t (x+t • W)
      let rv:=fun t:ℝ=>FV t (x+t • W)
      let gu:=fun t:ℝ=>fderiv ℝ (FU t) (x+t • W)
      let gv:=fun t:ℝ=>fderiv ℝ (FV t) (x+t • W)
      HasDerivAt ru (deriv ru 0) 0 ∧ HasDerivAt rv (deriv rv 0) 0 ∧
      HasDerivAt gu (deriv gu 0) 0 ∧ HasDerivAt gv (deriv gv 0) 0 ∧
      |ru 0|+‖gu 0‖+|deriv ru 0|+‖deriv gu 0‖+
        |rv 0|+‖gv 0‖+|deriv rv 0|+‖deriv gv 0‖≤C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,C,hP,hC,hmain⟩:=uniform_matched_far_remainder_moving_jet_bound (R:=R)
    hΩ hb hgraph hJ hk₀ hk hm hE hM hB hd hr
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ hpP hκ hp hq n z ξ hz j hell hs hvel v hv hball RU RV hR x hxball hdx hxR W hW FU FV ru rv gu gv
  let TU:=fun (t:ℝ) y=>physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
    (z (ξ+t • v) j).1 ((ξ+t • v) j) y-RU t j y
  let TV:=fun (t:ℝ) y=>physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
    (z (ξ+t • v) j).1 ((ξ+t • v) j) y-RV t j y
  let X:=fun t:ℝ=>x+t • W
  have hh:=hmain p κ hpP hκ hp hq n z ξ hz j hell hs hvel v hv hball
    (fun t=>RU t j) (fun t=>RV t j) hR x hxball hdx hxR W hW
  have hpath:ContinuousAt (fun t:ℝ=>ξ+t • v) 0:=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hc:ContinuousAt (fun t:ℝ=>(ξ+t • v) j) 0:=
    (continuous_apply j).continuousAt.comp hpath
  have hx:ξ j∈Ω:=hball (mem_ball_self hd)
  have hpole:∀ᶠt in 𝓝 (0:ℝ),(ξ+t • v) j∈Ω:=hc.eventually (by simpa using hΩ.mem_nhds hx)
  have hX:ContinuousAt X 0:=continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hsep:∀ᶠt in 𝓝 (0:ℝ),X t≠(ξ+t • v) j:=by
    have hn:ContinuousAt (fun t:ℝ=>‖X t-(ξ+t • v) j‖) 0:=(hX.sub hc).norm
    have hpos:0<‖X 0-(ξ+(0:ℝ) • v) j‖:=by simpa [X] using hd.trans_le hdx
    filter_upwards [hn.eventually (Ioi_mem_nhds hpos)] with t ht
    exact sub_ne_zero.mp (norm_pos_iff.mp ht)
  have he:∀ᶠt in 𝓝 (0:ℝ),(FU t=ᶠ[𝓝 (X t)] TU t) ∧ (FV t=ᶠ[𝓝 (X t)] TV t):=by
    filter_upwards [hpole,hsep] with t htΩ htsep
    have hne:∀ᶠy in 𝓝 (X t),y≠(ξ+t • v) j:=
      (isOpen_ne_fun continuous_id continuous_const).mem_nhds htsep
    have hpairs:∀ᶠy in 𝓝 (X t),FU t y=TU t y ∧ FV t y=TV t y:=by
      filter_upwards [hne] with y hy
      have ho:=actual_projection_outer_tail hΩ hb hgraph p κ hp hq
        (ξ+t • v) (z (ξ+t • v)) (RU t) (RV t) j y htΩ hy
      have ht:=matched_physical_tail_eq p κ (z (ξ+t • v) j).2 (z (ξ+t • v) j).1 hp hq ((ξ+t • v) j) y
      refine ⟨ho.1.trans ?_,ho.2.trans ?_⟩
      · exact congrArg (fun q:ℝ=>q-RU t j y) ht.1.symm
      · exact congrArg (fun q:ℝ=>q-RV t j y) ht.2.symm
    exact ⟨hpairs.mono (fun _ hy=>hy.1),hpairs.mono (fun _ hy=>hy.2)⟩
  have heu:(fun t=>FU t (X t))=ᶠ[𝓝 (0:ℝ)] (fun t=>TU t (X t)):=
    he.mono (fun _ ht=>ht.1.self_of_nhds)
  have hev:(fun t=>FV t (X t))=ᶠ[𝓝 (0:ℝ)] (fun t=>TV t (X t)):=
    he.mono (fun _ ht=>ht.2.self_of_nhds)
  have hegu:(fun t=>fderiv ℝ (FU t) (X t))=ᶠ[𝓝 (0:ℝ)] (fun t=>fderiv ℝ (TU t) (X t)):=
    he.mono (fun _ ht=>ht.1.fderiv_eq (𝕜:=ℝ))
  have hegv:(fun t=>fderiv ℝ (FV t) (X t))=ᶠ[𝓝 (0:ℝ)] (fun t=>fderiv ℝ (TV t) (X t)):=
    he.mono (fun _ ht=>ht.2.fderiv_eq (𝕜:=ℝ))
  refine ⟨(hh.1.congr_of_eventuallyEq heu).differentiableAt.hasDerivAt,
    (hh.2.1.congr_of_eventuallyEq hev).differentiableAt.hasDerivAt,
    (hh.2.2.1.congr_of_eventuallyEq hegu).differentiableAt.hasDerivAt,
    (hh.2.2.2.1.congr_of_eventuallyEq hegv).differentiableAt.hasDerivAt,?_⟩
  change |(fun t=>FU t (X t)) 0|+‖(fun t=>fderiv ℝ (FU t) (X t)) 0‖+
    |deriv (fun t=>FU t (X t)) 0|+‖deriv (fun t=>fderiv ℝ (FU t) (X t)) 0‖+
    |(fun t=>FV t (X t)) 0|+‖(fun t=>fderiv ℝ (FV t) (X t)) 0‖+
    |deriv (fun t=>FV t (X t)) 0|+‖deriv (fun t=>fderiv ℝ (FV t) (X t)) 0‖≤_
  rw [heu.self_of_nhds,hev.self_of_nhds,hegu.self_of_nhds,hegv.self_of_nhds,
    heu.deriv_eq,hev.deriv_eq,hegu.deriv_eq,hegv.deriv_eq]
  exact hh.2.2.2.2

end PlanarArxiv.Construction
