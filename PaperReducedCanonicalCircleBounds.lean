import PaperConstructionMatching
import GeometricCompactSlice
import ReducedPoleFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Metric
open scoped Topology ContDiff BigOperators
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations
namespace PlanarArxiv.Construction
open Geometric MatchingGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual canonical Green spatial C1 bounds on all fixed testing circles
are uniform on the original compact family of separated centers. -/
theorem canonical_green_testing_circles_uniform_C1 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {K : Set (Fin N→E)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃C : ℝ,0 < C ∧ ∀ξ∈K,∀i j : Fin N,∀θ : ℝ,
      let x:=ξ i+(3*ρ) • circleNormal θ
      ContDiffAt ℝ 1 (fun y=>canonicalGreen hΩ hb hgraph (y,ξ j)) x ∧
      |canonicalGreen hΩ hb hgraph (x,ξ j)| ≤ C ∧
      ‖fderiv ℝ (fun y=>canonicalGreen hΩ hb hgraph (y,ξ j)) x‖ ≤ C := by
  classical
  have hpair (i j : Fin N) : ∃C : ℝ,0 < C ∧ ∀ξ∈K,∀x∈sphere (ξ i) (3*ρ),
      ContDiffAt ℝ 1 (fun y=>canonicalGreen hΩ hb hgraph (y,ξ j)) x ∧
      |canonicalGreen hΩ hb hgraph (x,ξ j)| ≤ C ∧
      ‖fderiv ℝ (fun y=>canonicalGreen hΩ hb hgraph (y,ξ j)) x‖ ≤ C := by
    let T : (Fin N→E)×E→E×E := fun z=>(z.1 i+z.2,z.1 j)
    have hT : Continuous T :=
      (((continuous_apply i).comp continuous_fst).add continuous_snd).prodMk
        ((continuous_apply j).comp continuous_fst)
    have hcompact : IsCompact (T '' (K×ˢsphere (0:E) (3*ρ))) :=
      (hK.prod (isCompact_sphere 0 (3*ρ))).image hT
    have hF : ∀z∈T '' (K×ˢsphere (0:E) (3*ρ)),ContDiffAt ℝ 1 (canonicalGreen hΩ hb hgraph) z := by
      rintro _ ⟨⟨ξ,y⟩,⟨hξ,hy⟩,rfl⟩
      have hnorm : ‖y‖=3*ρ := by simpa only [mem_sphere,dist_eq_norm,sub_zero] using hy
      have hi : ξ i+y∈ball (ξ i) (4*ρ) := by
        simp only [mem_ball,dist_eq_norm,add_sub_cancel_left,hnorm]
        linarith
      have hxΩ := hinside ξ hξ i hi
      have hjΩ := hinside ξ hξ j (mem_ball_self (by positivity))
      have hne : ξ i+y≠ξ j := by
        by_cases hij : i=j
        · subst j
          intro he
          have hz : y=0 := add_left_cancel (he.trans (add_zero _).symm)
          rw [hz,norm_zero] at hnorm
          linarith
        · intro he
          exact Set.disjoint_left.mp (hsep ξ hξ i j hij) hi
            (he.symm ▸ mem_ball_self (by positivity))
      have hopen : IsOpen {z:E×E|z.1∈Ω ∧ z.2∈Ω ∧ z.1≠z.2} :=
        (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
          (isOpen_ne_fun continuous_fst continuous_snd))
      exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) _ ⟨hxΩ,hjΩ,hne⟩).contDiffAt
        (hopen.mem_nhds ⟨hxΩ,hjΩ,hne⟩)
    obtain ⟨C,hC,hBound⟩ := compact_joint_C1_spatial_bound hcompact hF
    refine ⟨C,hC,?_⟩
    intro ξ hξ x hx
    apply hBound (x,ξ j)
    refine ⟨(ξ,x-ξ i),⟨hξ,?_⟩,?_⟩
    · simpa only [mem_sphere,dist_eq_norm,sub_zero] using hx
    · dsimp only [T]; congr 1; abel
  choose C hC hBound using hpair
  refine ⟨1+∑i,∑j,C i j,
    add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>(hC i j).le))),?_⟩
  intro ξ hξ i j θ x
  have hx : x∈sphere (ξ i) (3*ρ) := by
    simp only [x,mem_sphere,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      circleNormal_norm,mul_one,abs_of_pos (by positivity : 0 < 3*ρ)]
  obtain ⟨hreg,hval,hder⟩ := hBound i j ξ hξ x hx
  have h1 : C i j ≤ ∑b,C i b :=
    Finset.single_le_sum (fun b _=>(hC i b).le) (Finset.mem_univ j)
  have h2 : (∑b,C i b) ≤ ∑a,∑b,C a b :=
    Finset.single_le_sum (fun a _=>Finset.sum_nonneg (fun b _=>(hC a b).le)) (Finset.mem_univ i)
  refine ⟨hreg,?_,?_⟩ <;> linarith

end PlanarArxiv.Construction
