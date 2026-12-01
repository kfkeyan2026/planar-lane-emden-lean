import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Basic

set_option autoImplicit false
set_option warningAsError true
open Set Filter Metric
open scoped Topology
namespace PlanarPDE.RobinMinimum

/-- Locally available reversible transports connect every two points of a
preconnected domain. This lemma does not assume the global transport. -/
theorem transport_relation_of_local {X : Type*} [MetricSpace X]
    {Ω : Set X} (hconn : IsPreconnected Ω) (R : X → X → Prop)
    (hlocal : ∀a∈Ω,∃r>0,∀b∈ball a r,b∈Ω → R a b)
    (htrans : ∀a b c,a∈Ω → b∈Ω → c∈Ω → R a b → R b c → R a c)
    (hsymm : ∀a b,a∈Ω → b∈Ω → R a b → R b a)
    {a b : X} (ha : a∈Ω) (hb : b∈Ω) : R a b := by
  apply hconn.induction₂ R _ htrans hsymm ha hb
  intro x hx
  obtain ⟨r,hr,hball⟩ := hlocal x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),self_mem_nhdsWithin]
    with y hy hyΩ
  exact hball y hy hyΩ

end PlanarPDE.RobinMinimum
