import MatchingExchangeCanonicalMatching
import MatchingExchangeResidualLimit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.MatchingExchange
open Matching ProjectionCell
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem matching_limit_state_unique {ι : Type*} {l : Filter ι} [NeBot l]
    {n : ℕ} {κ : ℝ} (hκ : 0<κ)
    (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E)
    (hR : ∀i,ContDiffAt ℝ 1 R (ξ i))
    (hG : ∀i j,i≠j → ContDiffAt ℝ 1 (fun w:E×E=>G w.1 w.2) (ξ i,ξ j))
    {p : ι→ℝ} {z : ι→Fin n→ℝ×ℝ} {z0 : Fin n→ℝ×ℝ}
    (hp : Tendsto p l atTop) (hz : Tendsto z l (𝓝 z0))
    (hF : Tendsto (fun a=>matchingSystem (p a) κ R G ξ (z a)) l (𝓝 0)) :
    z0=leadingConfiguration κ R G ξ := by
  have he := tendsto_nhds_unique (actual_matching_system_tendsto hκ R G ξ hR hG hp hz) hF
  funext i
  have hi := congrFun he i
  have hc := (limiting_matching_unique hκ (configurationPhi R G ξ i) (z0 i).1 (z0 i).2).mp
    ⟨congrArg Prod.fst hi,congrArg Prod.snd hi⟩
  exact Prod.ext hc.1 hc.2

/-- Once the genuine scalar exchange limits are supplied, the actual
matching residual and invertible leading equations force both coefficient
identities. No transformed matching branch is postulated. -/
theorem matching_coefficients_identified_by_exchange {κ : ℝ} (hκ : 0<κ)
    (hlimits :
      let s:=massRatioParameter globalSolution κ
      let t:=radialT κ
      let C:=fun p:ℝ=>1+(s+t/p)/(κ*p)
      let D:=fun p:ℝ=>(C p)^((κ*p+1)/(p+1))
      let τ:=fun p:ℝ=>(C p)^(-(κ*p*p-1)/(2*(p+1)))
      Tendsto C atTop (𝓝 1) ∧ Tendsto D atTop (𝓝 1) ∧
      Tendsto (fun p:ℝ=>-Real.log (τ p)) atTop (𝓝 (s/2)) ∧
      Tendsto (fun p:ℝ=>κ*p*(p*((D p)⁻¹-1)+s)) atTop
        (𝓝 (-κ*t+(κ-1)*s+(κ+1)*s^2/2))) :
    radialLambda (1/κ)=radialLambda κ+massRatioParameter globalSolution κ/2 ∧
    radialT (1/κ)= -κ*radialT κ+(κ-1)*massRatioParameter globalSolution κ+
      (κ+1)*(massRatioParameter globalSolution κ)^2/2 := by
  let s:=massRatioParameter globalSolution κ
  let t:=radialT κ
  let C:=fun p:ℝ=>1+(s+t/p)/(κ*p)
  let D:=fun p:ℝ=>(C p)^((κ*p+1)/(p+1))
  let τ:=fun p:ℝ=>(C p)^(-(κ*p*p-1)/(2*(p+1)))
  let z:Fin 1→ℝ×ℝ:=fun _=>(radialLambda κ,t)
  let R:E→ℝ:=fun _=>0
  let G:E→E→ℝ:=fun _ _=>0
  let ξ:Fin 1→E:=fun _=>0
  change Tendsto C atTop (𝓝 1) ∧ Tendsto D atTop (𝓝 1) ∧
    Tendsto (fun p:ℝ=>-Real.log (τ p)) atTop (𝓝 (s/2)) ∧
    Tendsto (fun p:ℝ=>κ*p*(p*((D p)⁻¹-1)+s)) atTop
      (𝓝 (-κ*t+(κ-1)*s+(κ+1)*s^2/2)) at hlimits
  have hR : ∀i,ContDiffAt ℝ 1 R (ξ i) := fun _=>contDiffAt_const
  have hG : ∀i j,i≠j → ContDiffAt ℝ 1 (fun w:E×E=>G w.1 w.2) (ξ i,ξ j) :=
    fun _ _ _=>contDiffAt_const
  have hlead : leadingMatchingSystem κ R G ξ z=0 := by
    funext i
    have hc:=actual_leading_constants_solve hκ
    apply Prod.ext <;> dsimp [leadingMatchingSystem,configurationPhi,z,R,G,t] <;>
      simp only [Finset.sum_const_zero] <;> linarith [hc.1,hc.2]
  have hbase : Tendsto (fun p:ℝ=>matchingSystem p κ R G ξ z) atTop (𝓝 0) := by
    simpa only [hlead,id_eq] using actual_matching_system_tendsto hκ R G ξ hR hG
      tendsto_id (tendsto_const_nhds : Tendsto (fun _:ℝ=>z) atTop (𝓝 z))
  have hz : Tendsto (fun p:ℝ=>exchangedMatchingState p κ z) atTop
      (𝓝 (fun _:Fin 1=>(radialLambda κ+s/2,-κ*t+(κ-1)*s+(κ+1)*s^2/2))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have hshape : massRatioParameter globalSolution κ⁻¹= -s := by
      simpa only [one_div,s] using actual_shape_reciprocal globalSolution hκ
    simpa [exchangedMatchingState,z,C,D,τ,s,t,actual_shape_reciprocal globalSolution hκ,
      hshape,sub_eq_add_neg,mul_assoc,mul_left_comm,mul_comm] using
      ((tendsto_const_nhds : Tendsto (fun _:ℝ=>radialLambda κ) atTop (𝓝 (radialLambda κ))).add
        hlimits.2.2.1).prodMk_nhds hlimits.2.2.2
  have hq : Tendsto (fun p:ℝ=>κ*p) atTop atTop := tendsto_id.const_mul_atTop hκ
  have hs : ∀ᶠp:ℝ in atTop, -(κ*p)<s+t/p := by
    have ht : Tendsto (fun p:ℝ=>s+t/p) atTop (𝓝 s) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id :
        Tendsto (fun p:ℝ=>t/p) atTop (𝓝 0))
    filter_upwards [ht.eventually_const_lt (show s-1<s by linarith),
      hq.eventually (eventually_gt_atTop (1-s))] with p hp hqp
    linarith
  have hex : ∀ᶠp:ℝ in atTop,
      matchingSystem (κ*p) (1/κ) R G ξ (exchangedMatchingState p κ z)=
      fun i=>((matchingSystem p κ R G ξ z i).2/D p,(matchingSystem p κ R G ξ z i).1/C p) := by
    filter_upwards [eventually_gt_atTop (1:ℝ),hq.eventually (eventually_gt_atTop (1:ℝ)),hs]
      with p hp hqp hsp
    exact canonical_matching_system_exchange hp hκ hqp R G ξ z (fun _=>hsp)
  have htarget : Tendsto (fun p:ℝ=>matchingSystem (κ*p) (1/κ) R G ξ
      (exchangedMatchingState p κ z)) atTop (𝓝 0) := by
    apply Tendsto.congr' (Filter.EventuallyEq.symm hex)
    apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun p:ℝ=>((matchingSystem p κ R G ξ z i).2/D p,
      (matchingSystem p κ R G ξ z i).1/C p)) atTop (𝓝 ((0:ℝ),(0:ℝ)))
    simpa only [Pi.div_apply,Pi.zero_apply,Prod.fst_zero,Prod.snd_zero,zero_div] using
      ((hbase.apply_nhds i).snd_nhds.div hlimits.2.1 one_ne_zero).prodMk_nhds
        ((hbase.apply_nhds i).fst_nhds.div hlimits.1 one_ne_zero)
  have he := matching_limit_state_unique (one_div_pos.mpr hκ) R G ξ hR hG hq hz htarget
  have hi := congrFun he (0:Fin 1)
  have h1:=congrArg Prod.fst hi
  have h2:=congrArg Prod.snd hi
  simp only [leadingConfiguration,configurationPhi,R,G,Finset.sum_const_zero,sub_zero,
    mul_zero,zero_add] at h1 h2
  exact ⟨h1.symm,h2.symm⟩

end RadialPower.MatchingExchange
