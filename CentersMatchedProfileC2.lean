import CentersFiniteProfileC2
import GeometricMatchedIdentity
import ProjectionParameterShift
import FiniteExpansionUniformCutoff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set RadialShooting
open scoped ContDiff
namespace RadialPower.ReducedEquations
open Geometric
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal shifted matched finite profiles have the canonical spatial
C2 expansion at rate 1/p, including the central point. -/
theorem actual_matched_profile_C2_rate {k₀ k₁ m l u H R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀≤k₁)
    (hH:0≤H) (hR:0≤R) :
    ∃P C:ℝ,0 < P ∧ 0 < C ∧ ∀p κ t:ℝ,P≤p→κ∈Icc k₀ k₁→|t|≤H→
      ∀hp:1 < p,∀hq:1 < κ*p,
      let a:=matchedProfile p κ t hp hq
      let b:=globalSolution (massRatioParameter globalSolution κ)
      ContDiff ℝ 2 (fun y:E=>a.u ‖y‖-b.u ‖y‖) ∧
      ContDiff ℝ 2 (fun y:E=>a.v ‖y‖-b.v ‖y‖) ∧
      ∀x:E,‖x‖≤R→∀n:ℕ,n≤2→
        ‖iteratedFDeriv ℝ n (fun y:E=>a.u ‖y‖-b.u ‖y‖) x‖+
        ‖iteratedFDeriv ℝ n (fun y:E=>a.v ‖y‖-b.v ‖y‖) x‖≤C/p := by
  let S:=|l|+|u|
  have hS:0≤S:=by dsimp [S]; positivity
  have hsabs:∀s∈Icc l u,|s|≤S:=by
    intro s hs
    rw [abs_le]
    dsimp [S]
    constructor <;> linarith [hs.1,hs.2,neg_abs_le l,le_abs_self u,abs_nonneg l,abs_nonneg u]
  obtain ⟨δ,D,hδ,hD,hbound⟩:=finite_power_shifted_planar_C2_bound S R hS hR
  obtain ⟨P₀,hP₀,hshift⟩:=hJ.uniform_shift hk₀ hk hH
  obtain ⟨P₁,hP₁,hcut⟩:=expansion_uniform_power_cutoff hk₀ hδ l
  refine ⟨P₀+P₁,D*(1+1/k₀+H),by positivity,by positivity,?_⟩
  intro p κ t hpP hκ ht hp hq a b
  have hp0:0 < p:=by linarith
  have hκ0:0 < κ:=hk₀.trans_le hκ.1
  have hs:=hshift p κ t (by linarith) hκ ht
  have hc:=hcut p κ _ (by linarith) hκ.1 hs.1
  have hb:=hbound p (κ*p) _ _ hp hq hc.2.2.1 hc.2.2.2.1 (hsabs _ hs)
    (hsabs _ ⟨(hJ.contains κ hκ).1.le,(hJ.contains κ hκ).2.le⟩) a b
  refine ⟨hb.1,hb.2.1,?_⟩
  have hqinv:1/(κ*p)≤(1/k₀)/p:=calc
    _≤1/(k₀*p):=one_div_le_one_div_of_le (mul_pos hk₀ hp0) (mul_le_mul_of_nonneg_right hκ.1 hp0.le)
    _=(1/k₀)/p:=by ring
  have hshiftabs:|massRatioParameter globalSolution κ+t/p-massRatioParameter globalSolution κ|≤H/p:=by
    rw [add_sub_cancel_left,abs_div,abs_of_pos hp0]
    exact div_le_div_of_nonneg_right ht hp0.le
  intro x hx n hn
  calc
    _≤D*(1/p+1/(κ*p)+|massRatioParameter globalSolution κ+t/p-massRatioParameter globalSolution κ|):=hb.2.2 x hx n hn
    _≤D*(1/p+(1/k₀)/p+H/p):=mul_le_mul_of_nonneg_left (by linarith) hD.le
    _=D*(1+1/k₀+H)/p:=by ring

end RadialPower.ReducedEquations
