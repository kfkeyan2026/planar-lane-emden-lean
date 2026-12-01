import PaperNonlinearExteriorCutoffReturn

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Construction
local notation "E" => PlanarPDE.Plane

theorem original_configuration_cutoff_geometry {N:ℕ} {Ω:Set E} {ξ:Fin N→E}
    {ρ r:ℝ} (hρ:0<ρ) (_hr:0<r) (hrρ:r≤ρ)
    (hinside:∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    (∀i,ball (ξ i) r⊆Ω) ∧ (∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) := by
  constructor
  · intro i
    exact (ball_subset_ball (by linarith)).trans (hinside i)
  · intro i j hij
    have hj:ξ j∈ball (ξ j) (4*ρ) := mem_ball_self (by positivity)
    have hi:ξ j∉ball (ξ i) (4*ρ) := fun hh=>(Set.disjoint_left.mp (hsep i j hij)) hh hj
    have hd:4*ρ≤dist (ξ j) (ξ i) := le_of_not_gt hi
    rw [dist_comm] at hd
    linarith

theorem finiteExteriorCutoff_active_far {N:ℕ} {ξ:Fin N→E} {r:ℝ} (hr:0<r)
    (hsep:∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) {x:E}
    (hx:finiteExteriorCutoff ξ r hr x≠0) : ∀i,r/4≤dist x (ξ i) := by
  intro i
  exact le_of_not_gt (fun h=>hx (finiteExteriorCutoff_zero hr hsep h))

theorem finiteExteriorCutoff_mul_nested {N:ℕ} {ξ:Fin N→E} {r:ℝ} (hr:0<r)
    (hsep:∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) (g:ℝ→ℝ) (u:E→ℝ) (x:E) :
    finiteExteriorCutoff ξ r hr x*g (u x)=
      finiteExteriorCutoff ξ r hr x*g (finiteExteriorCutoff ξ (r/4) (by positivity) x*u x) := by
  by_cases hx:finiteExteriorCutoff ξ r hr x=0
  · rw [hx,zero_mul,zero_mul]
  · rw [finiteExteriorCutoff_nested hr hsep hx,one_mul]

theorem finiteExteriorCutoff_mul_lift {N:ℕ} {ξ:Fin N→E} {r:ℝ} (hr:0<r)
    (hsep:∀i j,i≠j→2*r≤dist (ξ i) (ξ j)) {f g:E→ℝ}
    (he:∀x,(∀i,r/8≤dist x (ξ i))→f x=g x) :
    (fun x=>finiteExteriorCutoff ξ r hr x*f x)=
      (fun x=>finiteExteriorCutoff ξ r hr x*g x) := by
  funext x
  by_cases hx:finiteExteriorCutoff ξ r hr x=0
  · rw [hx,zero_mul,zero_mul]
  · rw [he x (fun i=>by have hi:=finiteExteriorCutoff_active_far hr hsep hx i; linarith)]

end PlanarArxiv.Construction
