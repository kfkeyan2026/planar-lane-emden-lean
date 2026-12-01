import ConstructedNondegenerateTangentParameter

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TransportCorrection
open NonlinearFixedPoint ProjectedLinear ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Differentiate the actual total pair on the fixed physical domain.
At a zero of the multiplier vector the moving-basis term vanishes, while
the derivative of that multiplier vector remains in the original equation. -/
theorem ambient_total_tangent_at_zero_multiplier
    {X ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {Ω : Set E} [CompactSpace (closure Ω)]
    (p q : ℝ) (hp : 1 < p) (hq : 1 < q)
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (T : X → ((closure Ω →ᵇ ℝ) × (closure Ω →ᵇ ℝ)) × (ι → ℝ))
    (Q : X → ι → closure Ω →ᵇ ℝ) {a : X} (v : X)
    (hT : ContDiffAt ℝ 1 T a) (hQ : ContDiffAt ℝ 1 Q a)
    (heq : ∀ᶠ b in 𝓝 a,
      (T b).1.1=G (bcfPositivePower p hp (T b).1.2+bcfFiniteSource (Q b) (T b).2) ∧
      (T b).1.2=G (bcfPositivePower q hq (T b).1.1+bcfFiniteSource (Q b) (T b).2))
    (hboundary : ∀ᶠ b in 𝓝 a,
      EqOn (closedDatumExtension (T b).1.1) (fun _ => 0) (frontier Ω) ∧
      EqOn (closedDatumExtension (T b).1.2) (fun _ => 0) (frontier Ω))
    (hc0 : (T a).2=0) :
    let DT:=fderiv ℝ T a v
    HasDerivAt (fun t:ℝ => T (a+t • v)) DT 0 ∧
    (∀x∈closure Ω,
      HasDerivAt (fun t:ℝ => closedDatumExtension (T (a+t • v)).1.1 x)
        (closedDatumExtension DT.1.1 x) 0 ∧
      HasDerivAt (fun t:ℝ => closedDatumExtension (T (a+t • v)).1.2 x)
        (closedDatumExtension DT.1.2 x) 0) ∧
    EqOn (closedDatumExtension DT.1.1) (fun _ => 0) (frontier Ω) ∧
    EqOn (closedDatumExtension DT.1.2) (fun _ => 0) (frontier Ω) ∧
    IsH01Poisson Ω
      (fun x => p*(max (closedDatumExtension (T a).1.2 x) 0)^(p-1)*closedDatumExtension DT.1.2 x+
        ∑i,DT.2 i*closedDatumExtension (Q a i) x) (closedDatumExtension DT.1.1) ∧
    IsH01Poisson Ω
      (fun x => q*(max (closedDatumExtension (T a).1.1 x) 0)^(q-1)*closedDatumExtension DT.1.1 x+
        ∑i,DT.2 i*closedDatumExtension (Q a i) x) (closedDatumExtension DT.1.2) := by
  intro DT
  let γ:ℝ→X:=fun t=>a+t • v
  have hγ:HasDerivAt γ v 0:=by
    simpa only [γ,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add a
  have hD:HasDerivAt (fun t=>T (γ t)) DT 0:=by
    have hh:HasFDerivAt T (fderiv ℝ T a) (γ 0):=by
      simpa only [γ,zero_smul,add_zero] using (hT.differentiableAt (by norm_num)).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hγ
  have hDQ:HasDerivAt (fun t=>Q (γ t)) (fderiv ℝ Q a v) 0:=by
    have hh:HasFDerivAt Q (fderiv ℝ Q a) (γ 0):=by
      simpa only [γ,zero_smul,add_zero] using (hQ.differentiableAt (by norm_num)).hasFDerivAt
    exact hh.comp_hasDerivAt 0 hγ
  have hpair:HasDerivAt (fun t=>(T (γ t)).1) DT.1 0:=
    (ContinuousLinearMap.fst ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (ι→ℝ)).hasFDerivAt.comp_hasDerivAt 0 hD
  have hU:HasDerivAt (fun t=>(T (γ t)).1.1) DT.1.1 0:=
    (ContinuousLinearMap.fst ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hpair
  have hV:HasDerivAt (fun t=>(T (γ t)).1.2) DT.1.2 0:=
    (ContinuousLinearMap.snd ℝ (closure Ω →ᵇ ℝ) (closure Ω →ᵇ ℝ)).hasFDerivAt.comp_hasDerivAt 0 hpair
  have hDc:HasDerivAt (fun t=>(T (γ t)).2) DT.2 0:=
    (ContinuousLinearMap.snd ℝ ((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (ι→ℝ)).hasFDerivAt.comp_hasDerivAt 0 hD
  have hci (i:ι):HasDerivAt (fun t=>(T (γ t)).2 i) (DT.2 i) 0:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι=>ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hDc
  have hQi (i:ι):HasDerivAt (fun t=>Q (γ t) i) (fderiv ℝ Q a v i) 0:=
    (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι=>closure Ω →ᵇ ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hDQ
  have ht:Tendsto γ (𝓝 0) (𝓝 a):=by
    simpa only [ContinuousAt,γ,zero_smul,add_zero] using hγ.continuousAt
  have hEq:=ht.eventually heq
  have hB:=ht.eventually hboundary
  have hc:(T (γ 0)).2=0:=by simpa only [γ,zero_smul,add_zero] using hc0
  obtain ⟨hUp,hUzero⟩:=bcf_tangent_pointwise_and_boundary _ _ 0 hU (hB.mono fun _ h=>h.1)
  obtain ⟨hVp,hVzero⟩:=bcf_tangent_pointwise_and_boundary _ _ 0 hV (hB.mono fun _ h=>h.2)
  refine ⟨hD,fun x hx=>⟨hUp x hx,hVp x hx⟩,hUzero,hVzero,?_,?_⟩
  · have hh:=total_tangent_isH01Poisson_at_zero_multiplier p hp G hG
      (fun t=>(T (γ t)).1.1) (fun t=>(T (γ t)).1.2) (fun t=>Q (γ t))
      (fun t=>(T (γ t)).2) DT.1.1 DT.1.2 (fderiv ℝ Q a v) DT.2 0
      hU hV hQi hci (hEq.mono fun _ h=>h.1) hc
    simpa only [γ,zero_smul,add_zero] using hh
  · have hh:=total_tangent_isH01Poisson_at_zero_multiplier q hq G hG
      (fun t=>(T (γ t)).1.2) (fun t=>(T (γ t)).1.1) (fun t=>Q (γ t))
      (fun t=>(T (γ t)).2) DT.1.2 DT.1.1 (fderiv ℝ Q a v) DT.2 0
      hV hU hQi hci (hEq.mono fun _ h=>h.2) hc
    simpa only [γ,zero_smul,add_zero] using hh

end RadialPower.TransportCorrection
