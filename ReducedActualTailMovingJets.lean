import ReducedMovingCutoffGerm

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionSpatial ProjectionCell ReducedEquations
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal physical tail has true moving value and gradient derivatives.
The spatially regularized Taylor expansion is transferred on a moving germ. -/
theorem uniform_actual_tail_moving_jet
    {k₀ k₁ m l u : ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) :
    ∃P:ℝ,0<P ∧ ∀p κ s:ℝ,P≤p → κ∈Icc k₀ k₁ → s∈Icc l u →
      ∀b:Bool,∀L σ:ℝ→ℝ,∀ξ:ℝ→Plane,∀L' σ':ℝ,∀ξ':Plane,∀d:ℝ,∀_hd:0<d,
      σ 0=s → HasDerivAt L L' 0 → HasDerivAt σ σ' 0 → HasDerivAt ξ ξ' 0 →
      Real.exp (-L 0)<d/4 →
      let F:=fun t y=>selectedTailAmplitude b p κ (L t)*
        selectedOriginalTail b (p,(κ,σ t)) (Real.exp (L t)*‖y-ξ t‖)
      ∃D:Plane→ℝ,ContDiff ℝ 2 D ∧ ∀X:ℝ→Plane,∀w:Plane,
        HasDerivAt X w 0 → d≤‖X 0-ξ 0‖ →
        ContDiffAt ℝ 2 (F 0) (X 0) ∧
        HasDerivAt (fun t=>F t (X t)) (D (X 0)+fderiv ℝ (F 0) (X 0) w) 0 ∧
        HasDerivAt (fun t=>fderiv ℝ (F t) (X t))
          (fderiv ℝ D (X 0)+fderiv ℝ (fderiv ℝ (F 0)) (X 0) w) 0 := by
  obtain ⟨P,η,hP,hη,hT⟩:=uniform_actual_cutoff_compact_two_jet_taylor hJ hk₀ hk hm
  refine ⟨P,hP,?_⟩
  intro p κ s hp hκ hs b L σ ξ L' σ' ξ' d hd hs0 hL hσ hξ hscale F
  let G:=fun x=>exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
    selectedOriginalTail b (p,(κ,s)) (‖x-ξ 0‖/Real.exp (-L 0)))
  let D₀:=fun x=>exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
    deriv (fun τ=>selectedOriginalTail b (p,(κ,τ)) (‖x-ξ 0‖/Real.exp (-L 0))) s)
  let D:=fun x=>(selectedTailLogSlope b p κ*L')*G x+
    fderiv ℝ G x (L' • (x-ξ 0)-ξ')+σ'*D₀ x
  let H:=selectedMovingCutoff b p κ s d η hd L σ ξ
  have ht:=hT p κ s hp hκ hs b L σ ξ L' σ' ξ' d hd hs0 hL hσ hξ hscale
  change (∀t,ContDiff ℝ 4 (H t)) ∧ ContDiff ℝ 2 D ∧ _ at ht
  refine ⟨D,ht.2.1,?_⟩
  intro X w hX hx
  have hA0:selectedTailAmplitude b p κ (L 0)≠0 := by
    have hp0:0<p:=hP.trans_le hp
    have hq0:0<κ*p:=mul_pos (hk₀.trans_le hκ.1) hp0
    cases b <;> dsimp [selectedTailAmplitude]
    · exact (div_pos (Real.exp_pos _) hp0).ne'
    · exact (div_pos (Real.exp_pos _) hq0).ne'
  have he:=selectedMovingCutoff_moving_eventuallyEq b p κ s d η hd hη L σ ξ X
    hL.continuousAt hσ.continuousAt hξ.continuousAt hX.continuousAt hs0 hA0 hx
  change ∀ᶠt in 𝓝 (0:ℝ),H t=ᶠ[𝓝 (X t)] F t at he
  have he0:H 0=ᶠ[𝓝 (X 0)] F 0:=he.self_of_nhds
  have hF2:ContDiffAt ℝ 2 (F 0) (X 0):=
    (((ht.1 0).of_le (by norm_num)).contDiffAt).congr_of_eventuallyEq he0.symm
  let S:=closedBall (X 0) 1
  have hXS:∀ᶠt in 𝓝 (0:ℝ),X t∈S:=
    hX.continuousAt.eventually (closedBall_mem_nhds (X 0) (by norm_num))
  have htS:=ht.2.2 S (isCompact_closedBall (X 0) 1)
  have hval:=uniform_taylor_moving_evaluation_banach S H D X w hX hXS
    ((ht.1 0).differentiable (by norm_num) (X 0)) ht.2.1.continuous.continuousWithinAt (by
      intro ε hε
      filter_upwards [htS ε hε] with t hts
      intro x hxs
      simpa only [norm_iteratedFDeriv_zero,smul_eq_mul] using hts x hxs 0 (by norm_num))
  have hgrad:=two_jet_taylor_moving_gradient S H D
    (fun t=>(ht.1 t).of_le (by norm_num)) ht.2.1 (by
      intro ε hε
      filter_upwards [htS ε hε] with t hts
      intro x hxs n hn
      exact hts x hxs n (by omega)) X w hX hXS
  have hev:∀ᶠt in 𝓝 (0:ℝ),H t (X t)=F t (X t):=he.mono (fun _ hh=>hh.self_of_nhds)
  have heg:∀ᶠt in 𝓝 (0:ℝ),fderiv ℝ (H t) (X t)=fderiv ℝ (F t) (X t):=
    he.mono (fun _ hh=>hh.fderiv_eq (𝕜:=ℝ))
  rw [he0.fderiv_eq (𝕜:=ℝ)] at hval
  rw [(he0.fderiv (𝕜:=ℝ)).fderiv_eq (𝕜:=ℝ)] at hgrad
  exact ⟨hF2,hval.congr_of_eventuallyEq (Filter.EventuallyEq.symm hev),
    hgrad.congr_of_eventuallyEq (Filter.EventuallyEq.symm heg)⟩

end RadialPower.Transport
