import ReducedCanonicalProjectionCircleJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedProjectionOuterMovingJet
import PaperReducedCanonicalMatchingJetBounds
import ReducedCircleFlux

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Metric InnerProductSpace RadialShooting
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.Matching
namespace PlanarArxiv.Construction
open MatchingGreen ProjectionCell Geometric ReducedEquations ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The actual matching germ supplies all velocities. On every original
testing circle, the same projection minus its own leading Green term has
four genuine moving jets and a common exponentially small bound. -/
theorem uniform_canonical_projection_circle_moving_jet {n:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0<k₀) (hk:k₀≤k₁) (hm:2 < m) (hρ:0<ρ)
    {K:Set (Fin n→Plane)} (hK:IsCompact K) (hsub:K⊆admissibleConfigurations n Ω)
    (hinside:∀ξ∈K,∀j,ball (ξ j) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C:ℝ,1<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p→κ∈Icc k₀ k₁→∀hp:1<p,∀hq:1<κ*p,
    ∀z:(Fin n→Plane)→Fin n→ℝ×ℝ,∀ξ∈K,DifferentiableAt ℝ z ξ→
    (∀ᶠβ in 𝓝 ξ,‖z β-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hgraph)
        (fun x q=>canonicalGreen hΩ hb hgraph (x,q)) β (z β)=0)→
    ∀v:Fin n→Plane,‖v‖≤1→∀RU RV:ℝ→Fin n→Plane→ℝ,
    (∀j,∀ᶠt in 𝓝 (0:ℝ),ContinuousOn (RU t j) (closure Ω) ∧ ContinuousOn (RV t j) (closure Ω) ∧
      HarmonicOnNhd (RU t j) Ω ∧ HarmonicOnNhd (RV t j) Ω ∧
      EqOn (RU t j) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
      EqOn (RV t j) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω))→
    ∀i j:Fin n,∀θ:ℝ,let x:=ξ i+(3*ρ) • circleNormal θ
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
      let ru:=fun t:ℝ=>FU t (x+t • (v i))
      let rv:=fun t:ℝ=>FV t (x+t • (v i))
      let gu:=fun t:ℝ=>fderiv ℝ (FU t) (x+t • (v i))
      let gv:=fun t:ℝ=>fderiv ℝ (FV t) (x+t • (v i))
      HasDerivAt ru (deriv ru 0) 0 ∧ HasDerivAt rv (deriv rv 0) 0 ∧
      HasDerivAt gu (deriv gu 0) 0 ∧ HasDerivAt gv (deriv gv 0) 0 ∧
      |ru 0|+‖gu 0‖+|deriv ru 0|+‖deriv gu 0‖+
        |rv 0|+‖gv 0‖+|deriv rv 0|+‖deriv gv 0‖≤C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₀,E,M,V,hP₀,hE,_hM,hV,hbounds⟩:=uniform_actual_matching_jet_bounds hΩ hb hgraph hJ hk₀ hk hK hsub
  obtain ⟨R₀,_hR₀,hR⟩:=hb.exists_pos_norm_le
  obtain ⟨P₁,C,_hP₁,hC,hmain⟩:=uniform_matched_projection_outer_moving_jet_bound
    (R:=2*R₀) hΩ hb hgraph hJ hk₀ hk hm hE.le hV.le (show (0:ℝ)≤1 by norm_num)
    hρ (show 0<ρ/2 by positivity)
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ hp hq z ξ hξ hz hnear v hv RU RV htrace i j θ x FU FV ru rv gu gv
  obtain ⟨hz0,_hzD,hphys⟩:=hbounds p κ ((le_max_left _ _).trans hpP) hκ z ξ hξ hnear
  have hdist:‖x-ξ i‖=3*ρ:=by
    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,circleNormal_norm,mul_one,
      abs_of_pos (by positivity : 0<3*ρ)]
  have hxball:x∈ball (ξ i) (4*ρ):=by
    rw [mem_ball,dist_eq_norm,hdist]
    linarith
  have hxΩ:x∈Ω:=hinside ξ hξ i hxball
  have hbX:ball x (ρ/2)⊆Ω:=by
    intro y hy
    apply hinside ξ hξ i
    rw [mem_ball] at *
    have hxi:dist x (ξ i)=3*ρ:=by rw [dist_eq_norm,hdist]
    exact (dist_triangle y x (ξ i)).trans_lt (by linarith)
  have hfar:ρ≤‖x-ξ j‖:=by
    by_cases hij:i=j
    · subst j
      rw [hdist]
      linarith
    · have hn:x∉ball (ξ j) (4*ρ):=fun h=>Set.disjoint_left.mp (hsep ξ hξ i j hij) hxball h
      have hd:4*ρ≤‖x-ξ j‖:=by simpa only [mem_ball,dist_eq_norm,not_lt] using hn
      linarith
  have hupper:‖x-ξ j‖≤2*R₀:=(norm_sub_le x (ξ j)).trans
    (by linarith [hR x hxΩ,hR (ξ j) ((hsub hξ).1 j)])
  have hbj:ball (ξ j) ρ⊆Ω:=(ball_subset_ball (by linarith)).trans (hinside ξ hξ j)
  have hell:|(z ξ j).1|≤E:=by
    simpa only [Real.norm_eq_abs] using (norm_fst_le (z ξ j)).trans ((norm_le_pi_norm (z ξ) j).trans hz0)
  exact hmain p κ ((le_max_right _ _).trans hpP) hκ hp hq n z ξ hz j hell
    (hphys j).1 (hphys j).2 v hv hbj RU RV (htrace j) x hbX hfar hupper (v i)
      ((norm_le_pi_norm v i).trans hv)

end PlanarArxiv.Construction

