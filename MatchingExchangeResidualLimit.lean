import MatchingResidualVector
import MatchingInterval

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter RadialShooting
open scoped Topology
namespace RadialPower.MatchingExchange
open Matching
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual finite matching system converges to its true leading system
along every bounded convergent state path, with all residual bounds supplied
by the previously proved actual coefficient expansion. -/
theorem actual_matching_system_tendsto {ι : Type*} {l : Filter ι}
    {n : ℕ} {κ : ℝ} (hκ : 0<κ)
    (R : E→ℝ) (G : E→E→ℝ) (ξ : Fin n→E)
    (hR : ∀i,ContDiffAt ℝ 1 R (ξ i))
    (hG : ∀i j,i≠j → ContDiffAt ℝ 1 (fun w:E×E=>G w.1 w.2) (ξ i,ξ j))
    {p : ι→ℝ} {z : ι→Fin n→ℝ×ℝ} {z0 : Fin n→ℝ×ℝ}
    (hp : Tendsto p l atTop) (hz : Tendsto z l (𝓝 z0)) :
    Tendsto (fun a=>matchingSystem (p a) κ R G ξ (z a)) l
      (𝓝 (leadingMatchingSystem κ R G ξ z0)) := by
  obtain ⟨m,a,b,_hm,hJ⟩ := matching_parameter_interval_exists hκ le_rfl
  obtain ⟨P,A,_hP,_hA,hres⟩ := ExpansionParameterInterval.uniform_matching_residual_C1
    hJ hκ le_rfl (show 1≤‖z0‖+1 by linarith [norm_nonneg z0]) (isCompact_singleton (x:=ξ))
    (fun η hη=>by simpa only [mem_singleton_iff.mp hη] using hR)
    (fun η hη=>by simpa only [mem_singleton_iff.mp hη] using hG)
  have hsmall : Tendsto (fun a=>matchingResidual (p a) κ R G ξ (z a)) l (𝓝 0) := by
    apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop hp :
      Tendsto (fun a=>A/p a) l (𝓝 0))
    filter_upwards [hp.eventually (eventually_ge_atTop P),
      hz.norm.eventually_lt_const (show ‖z0‖<‖z0‖+1 by linarith)] with a ha hza
    exact (hres (p a) κ ha ⟨le_rfl,le_rfl⟩ ξ (mem_singleton ξ) (z a) hza.le).2.1
  have hc : Continuous (leadingMatchingSystem κ R G ξ) := by
    unfold leadingMatchingSystem
    fun_prop
  simpa only [Function.comp_apply,matchingResidual,sub_add_cancel,zero_add] using
    hsmall.add ((hc.tendsto z0).comp hz)

end RadialPower.MatchingExchange
