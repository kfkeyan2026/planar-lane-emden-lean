import PaperMorseDisjointCutoffs
import PaperMorseCoreCutoffs

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap DeGiorgi
open scoped Topology ENNReal InnerProductSpace BigOperators BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE RadialPower.ProjectionBoundaryGeometry
local notation "E" => PlanarPDE.Plane

/-- Uniform decay on the actual annular gradient support removes the
cutoff energy cost. No global bound on the solution sequence is assumed. -/
theorem cutoff_cost_tendsto_zero (D:Domain) (u:ℕ→E→ℝ)
    (hc:∀n,ContinuousOn (u n) (closure D.region))
    (η:E→ℝ) (hη:ContDiff ℝ 1 η)
    (hsmall:∀ε>0,∀ᶠn in atTop,∀x∈tsupport (smoothGradField η),|u n x|<ε):
    Tendsto (fun n=>∫x in D.region,(u n x)^2*‖smoothGradField η x‖^2) atTop (𝓝 0):=by
  let μ:=volume.restrict D.region
  have hg:Continuous (fun x=>‖smoothGradField η x‖^2):=(continuous_smoothGradField hη).norm.pow 2
  have hi:Integrable (fun x=>‖smoothGradField η x‖^2) μ:=
    (hg.continuousOn.integrableOn_compact D.compact).mono_set subset_closure
  have hmeas:∀ᶠn in atTop,AEStronglyMeasurable (fun x=>(u n x)^2*‖smoothGradField η x‖^2) μ:=
    Eventually.of_forall fun n=>(((hc n).pow 2).mul hg.continuousOn).mono subset_closure
      |>.aestronglyMeasurable D.isOpen.measurableSet
  have hb:∀ᶠn in atTop,∀ᵐx∂μ,‖(u n x)^2*‖smoothGradField η x‖^2‖≤‖smoothGradField η x‖^2:=by
    filter_upwards[hsmall 1 zero_lt_one] with n hn
    exact Eventually.of_forall fun x=>by
      by_cases hx:x∈tsupport (smoothGradField η)
      · rw[Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hu:(u n x)^2≤1:=by
          have ht:=sq_le_sq' (neg_le_of_abs_le (hn x hx).le) (le_of_abs_le (hn x hx).le)
          simpa using ht
        exact (mul_le_mul_of_nonneg_right hu (sq_nonneg _)).trans_eq (one_mul _)
      · simp only[image_eq_zero_of_notMem_tsupport hx,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero,le_refl]
  have ht:∀ᵐx∂μ,Tendsto (fun n=>(u n x)^2*‖smoothGradField η x‖^2) atTop (𝓝 (0:ℝ)):=by
    exact Eventually.of_forall fun x=>by
      by_cases hx:x∈tsupport (smoothGradField η)
      · have hu:Tendsto (fun n=>u n x) atTop (𝓝 0):=by
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          filter_upwards[hsmall ε hε] with n hn
          simpa only[Real.dist_eq,sub_zero] using hn x hx
        simpa using (hu.pow 2).mul_const (‖smoothGradField η x‖^2)
      · simp only[image_eq_zero_of_notMem_tsupport hx,norm_zero,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
        exact tendsto_const_nhds
  simpa only[integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun x=>‖smoothGradField η x‖^2) hmeas hb hi ht

/-- Positive limiting core energy and vanishing annular cost make every
localized direction genuinely negative for all sufficiently large n. -/
theorem scalar_cutoffs_eventually_negative (D:Domain) (p:ℕ→ℝ)
    (hp:∀n,2≤p n) (hpt:Tendsto p atTop atTop) (Z:∀n,Solution D (p n) (p n))
    {N:ℕ} (η:Fin N→E→ℝ) (hη:∀i,ContDiff ℝ 1 (η i))
    (hηc:∀i,HasCompactSupport (η i)) (hηs:∀i,tsupport (η i)⊆D.region)
    (hsep:∀i j,i≠j→Disjoint (tsupport (η i)) (tsupport (η j)))
    (M:Fin N→ℝ) (hM:∀i,0<M i)
    (hmass:∀i,Tendsto (fun n=>p n*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1))) atTop (𝓝 (M i)))
    (hsmall:∀i,∀ε>0,∀ᶠn in atTop,∀x∈tsupport (smoothGradField (η i)),|(Z n).u x|<ε):
    ∀ᶠn in atTop,N∈PaperRelativeIndex.negativeDimensions (physicalQ D (Z n) (hp n) (hp n)):=by
  have hn(i:Fin N):∀ᶠn in atTop,
      (∫x in D.region,((Z n).u x)^2*‖smoothGradField (η i) x‖^2)-
      (p n-1)*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1))<0:=by
    have hcost:=cutoff_cost_tendsto_zero D (fun n=>(Z n).u) (fun n=>(Z n).continuous_u)
      (η i) (hη i) (hsmall i)
    have hinv:Tendsto (fun n=>(p n)⁻¹) atTop (𝓝 (0:ℝ)):=tendsto_inv_atTop_zero.comp hpt
    have he:Tendsto (fun n=>(p n-1)*(∫x in D.region,η i x^2*((Z n).u x)^(p n+1)))
        atTop (𝓝 (M i)):=by
      have hh:=((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub hinv).mul (hmass i)
      have hpn(n:ℕ):p n≠0:=by have:=hp n;linarith
      convert hh using 1
      · funext n
        field_simp[hpn n]
      · simp
    have hlim:=hcost.sub he
    have hlt:(0:ℝ)-M i<0:=by linarith[hM i]
    exact hlim.eventually (eventually_lt_nhds hlt)
  filter_upwards[eventually_all.mpr hn] with n hn
  exact scalar_cutoff_negative_dimension D (hp n) (Z n) η hη hηc hηs hsep hn

end PlanarArxiv.GroundStateEnergy
