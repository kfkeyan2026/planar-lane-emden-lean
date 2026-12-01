import NonlinearPhysicalSourceRemainder
import ProjectionPhysicalFourthRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
noncomputable section
open Set Filter Metric InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace RadialPower.NonlinearFixedPoint
open ProjectionWeak ProjectionCell ProjectionTail ProjectionSpatial ProjectedLinear LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- All actual physical nonlinear source derivatives through order two are
uniformly small on fixed annuli. Their estimates follow from the genuine
cell equation and four derivatives of the actual logarithmic remainder. -/
theorem actual_physical_sources_annulus_two_jets {k₀ k₁ m l u d R H:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hd:0<d) (hH:0≤H) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ s ell:ℝ,
      P≤p→κ∈Icc k₀ k₁→s∈Icc l u→|ell|≤H→
      2<p ∧ 2<κ*p ∧ ∀a:PowerSolution p (κ*p) s,∀ξ x:E,
      d≤‖x-ξ‖→‖x-ξ‖≤R→
      let L:=p*concentrationRate κ+ell
      let δ:=Real.exp (-L)
      let ε:=Real.exp (-(p*concentrationRate κ))
      let U:=physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p) δ ξ a.u
      let V:=physicalRadialComponent (amplitudeV p (κ*p) L) p δ ξ a.v
      let f:=fun y:E=>(max (V y) 0)^p
      let g:=fun y:E=>(max (U y) 0)^(κ*p)
      ContDiffAt ℝ 2 f x ∧ ContDiffAt ℝ 2 g x ∧
      ∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖≤C*ε^(m-2)/p := by
  obtain ⟨P,C,hP,hC,hrem⟩ := actual_physical_remainder_four_jets (R:=R) hJ hk₀ hk hm hd hH
  refine ⟨P,2*C,hP,by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp2,hq2,_hstart,hr⟩ := hrem p κ s ell hp hκ hs hell
  refine ⟨hp2,hq2,?_⟩
  intro a ξ x hdx hxR L δ ε U V f g
  obtain ⟨hU,hV,hjets⟩ := hr a ξ x hdx hxR
  have hxne:x≠ξ := sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le hdx))
  have he := actual_physical_sources_remainder_germs a (by linarith) (by linarith) L ξ x hxne hU hV
  refine ⟨(negative_laplacian_contDiffAt_two hU).congr_of_eventuallyEq he.1,
    (negative_laplacian_contDiffAt_two hV).congr_of_eventuallyEq he.2,?_⟩
  intro n hn
  have heU : iteratedFDeriv ℝ n f x=iteratedFDeriv ℝ n
      (fun y:E=>-Laplacian.laplacian (fun z:E=>(amplitudeU p (κ*p) L/(κ*p))*
        logTailRemainder a.u (massA a) (tailC a) (‖z-ξ‖/δ)) y) x :=
    (he.1.iteratedFDeriv ℝ n).eq_of_nhds
  have heV : iteratedFDeriv ℝ n g x=iteratedFDeriv ℝ n
      (fun y:E=>-Laplacian.laplacian (fun z:E=>(amplitudeV p (κ*p) L/p)*
        logTailRemainder a.v (massB a) (tailD a) (‖z-ξ‖/δ)) y) x :=
    (he.2.iteratedFDeriv ℝ n).eq_of_nhds
  rw [heU,heV]
  have hnu := norm_iteratedFDeriv_negative_laplacian_local_le hU n hn
  have hnv := norm_iteratedFDeriv_negative_laplacian_local_le hV n hn
  have hsum := hjets (n+2) (by omega)
  calc
    _ ≤ 2*(C*ε^(m-2)/p) := by linarith
    _ = _ := by ring

end RadialPower.NonlinearFixedPoint
