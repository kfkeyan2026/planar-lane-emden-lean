import CentersCoordinatePullback
import PaperCentersActualRate
import ReducedCenterConfigurationNorm
import CentersLocalDegreeUniform
import CentersConfigurationDegreeCoordinates

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge CenterSelection
open DifferentialGeometry.LocalDegree
local notation "E" => EuclideanSpace ℝ (Fin 2)

def canonicalDegreeField {N : ℕ} (hN : 0 < N) {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x) :
    EuclideanSpace ℝ (Fin (N*2-1+1)) → EuclideanSpace ℝ (Fin (N*2-1+1)) :=
  fun x => (configurationDegreeCoordinates N hN).symm
    (canonicalInteractionGradient hΩ hb hgraph (configurationDegreeCoordinates N hN x))

/-- The actual normalized force is a small perturbation of the interaction
field. A nonzero genuine local degree selects zeros in one fixed isolating
ball, uniformly in the physical parameter, from the same original family. -/
theorem actual_reduced_family_degree_existence {N : ℕ} [NeZero N]
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg m η M Cc P₀ D : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    (hP₀ : 0 < P₀) (hD : 0 < D)
    (A : (p : ℝ) → P₀ ≤ p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K)
    (hA : ∀ p hp, Continuous (A p hp).normalizedForce ∧
      (∀ t : Icc k₀ k₁ × K, ∀ i : Fin N,
        ‖(A p hp).normalizedForce t i-canonicalInteractionGradient hΩ hb hgraph t.2 i‖ ≤ D*Real.log p/p ∧
        ((A p hp).force t i = 0 ↔ ∀ j : Fin 2, (A p hp).c t (i,j) = 0)) ∧
      ∀ t : Icc k₀ k₁ × K, 0 < canonicalOuterCoefficientU t.1*canonicalOuterCoefficientV t.1)
    {ξstar : Fin N → E} (hξstar : ξstar ∈ interior K)
    {dTop : ℕ} (e : EuclideanSpace ℝ (Fin (dTop+1)) ≃L[ℝ] (Fin N → E))
    (hi : isolatedZero (fun x => e.symm (canonicalInteractionGradient hΩ hb hgraph (e x)))
      (e.symm ξstar))
    (hd : euclideanLocalDegree _ _ hi ≠ 0) :
    ∃ (P : ℝ) (hPP₀ : P₀ ≤ P), 0 < P ∧
      ∃ Ξ : (p : ℝ) → P ≤ p → Icc k₀ k₁ → K,
        (∀ p hp κ,
          (∀ i, (A p (hPP₀.trans hp)).force (κ,Ξ p hp κ) i = 0) ∧
          (∀ j, (A p (hPP₀.trans hp)).c (κ,Ξ p hp κ) j = 0)) ∧
        ∀ ε > 0, ∃ Pε : ℝ, P ≤ Pε ∧ ∀ p (hp : P ≤ p), Pε ≤ p → ∀ κ,
          ‖(Ξ p hp κ : Fin N → E)-ξstar‖ < ε ∧
          ‖WithLp.toLp 2 (Ξ p hp κ : Fin N → E)-WithLp.toLp 2 ξstar‖ < ε := by
  classical
  let a := e.symm ξstar
  let F := fun x => e.symm (canonicalInteractionGradient hΩ hb hgraph (e x))
  have ha : a ∈ e ⁻¹' interior K := by simpa [a] using hξstar
  have ho : IsOpen (e ⁻¹' interior K) := isOpen_interior.preimage e.continuous
  obtain ⟨r,hr,hrball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  obtain ⟨R,δ,hR,hRr,hδ,hstable⟩ :=
    local_degree_uniform_stable_within hi hd (show 0 < r/2 by positivity)
  have hBK : e '' closedBall a R ⊆ K := by
    rintro y ⟨x,hx,rfl⟩
    apply interior_subset
    apply hrball
    exact (closedBall_subset_ball (by linarith : R < r)) hx
  let base : K := ⟨ξstar,interior_subset hξstar⟩
  let Bcoord : ℝ := ‖e.symm.toContinuousLinearMap‖+1
  have hBc : 0 < Bcoord := by dsimp [Bcoord]; positivity
  have hEc : ‖e.symm.toContinuousLinearMap‖ ≤ Bcoord := by dsimp [Bcoord]; linarith
  let err := fun p : ℝ => Bcoord*(D*Real.log p/p)
  have herrlim : Tendsto err atTop (𝓝 0) := by
    have hh := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul D).const_mul Bcoord
    simpa only [err,pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using hh
  obtain ⟨P₁,hP₁⟩ := Filter.eventually_atTop.1 (herrlim.eventually (gt_mem_nhds hδ))
  let P := max P₀ (max 1 P₁)
  have hPP₀ : P₀ ≤ P := le_max_left _ _
  have hpone {p : ℝ} (hp : P ≤ p) : 1 ≤ p :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  let G (p : ℝ) (hp : P ≤ p) (κ : Icc k₀ k₁) :=
    coordinatePullback e base (fun ξ => (A p (hPP₀.trans hp)).normalizedForce (κ,ξ))
  have hG (p : ℝ) (hp : P ≤ p) (κ : Icc k₀ k₁) :
      ContinuousOn (G p hp κ) (closedBall a R) :=
    coordinatePullback_continuousOn e base
      ((hA p (hPP₀.trans hp)).1.comp (continuous_const.prodMk continuous_id)) hBK
  have hclose (p : ℝ) (hp : P ≤ p) (κ : Icc k₀ k₁) :
      ∀ x ∈ closedBall a R, ‖G p hp κ x-F x‖ ≤ err p := by
    intro x hx
    have hp1 := hpone hp
    have hppos : 0 < p := zero_lt_one.trans_le hp1
    have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hraw : 0 ≤ D*Real.log p/p := by positivity
    have hmem : e x ∈ K := hBK ⟨x,hx,rfl⟩
    have hc : ‖(A p (hPP₀.trans hp)).normalizedForce (κ,⟨e x,hmem⟩)-
        canonicalInteractionGradient hΩ hb hgraph (e x)‖ ≤ D*Real.log p/p := by
      apply (pi_norm_le_iff_of_nonneg hraw).2
      intro i
      exact ((hA p (hPP₀.trans hp)).2.1 (κ,⟨e x,hmem⟩) i).1
    exact (coordinatePullback_error_bound e base
      (fun ξ : K => (A p (hPP₀.trans hp)).normalizedForce (κ,ξ))
      (canonicalInteractionGradient hΩ hb hgraph) (x := x) hmem hc).trans
      (mul_le_mul_of_nonneg_right hEc hraw)
  have hex (p : ℝ) (hp : P ≤ p) (κ : Icc k₀ k₁) :
      ∃ x ∈ ball a R, G p hp κ x = 0 := by
    have hpP₁ : P₁ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
    exact hstable (G p hp κ) (hG p hp κ)
      (fun x hx => (hclose p hp κ x (sphere_subset_closedBall hx)).trans_lt (hP₁ p hpP₁))
  choose X hXmem hXzero using hex
  let Ξ (p : ℝ) (hp : P ≤ p) (κ : Icc k₀ k₁) : K :=
    ⟨e (X p hp κ),hBK ⟨X p hp κ,ball_subset_closedBall (hXmem p hp κ),rfl⟩⟩
  refine ⟨P,hPP₀,hP₀.trans_le hPP₀,Ξ,?_,?_⟩
  · intro p hp κ
    have hmem : e (X p hp κ) ∈ K := (Ξ p hp κ).property
    have hnzero : (A p (hPP₀.trans hp)).normalizedForce (κ,Ξ p hp κ) = 0 :=
      (coordinatePullback_eq_zero_iff e base
        (fun ξ : K => (A p (hPP₀.trans hp)).normalizedForce (κ,ξ))
        (x := X p hp κ) hmem).1 (hXzero p hp κ)
    have hfzero : ∀ i, (A p (hPP₀.trans hp)).force (κ,Ξ p hp κ) i = 0 := by
      intro i
      have hn := congrFun hnzero i
      have hcpos : 0 < p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ) :=
        div_pos (sq_pos_of_pos (zero_lt_one.trans_le (hpone hp)))
          ((hA p (hPP₀.trans hp)).2.2 (κ,Ξ p hp κ))
      exact (smul_eq_zero.mp hn).resolve_left hcpos.ne'
    refine ⟨hfzero,?_⟩
    intro j
    exact (((hA p (hPP₀.trans hp)).2.1 (κ,Ξ p hp κ) j.1).2.mp (hfzero j.1)) j.2
  · intro ε hε
    obtain ⟨Knorm,hKn,hNorm⟩ := configuration_euclidean_norm_bound N
    let Bnorm : ℝ := Knorm*(‖e.toContinuousLinearMap‖+1)
    have hBnorm : 0 < Bnorm := by dsimp [Bnorm]; positivity
    obtain ⟨δloc,hδloc,hloc⟩ := compact_zero_localization (isCompact_closedBall a R)
      hR.continuousOn (fun x hx hz => (hR.zero_iff x hx).mp hz)
      (show 0 < ε/Bnorm by positivity)
    obtain ⟨P₂,hP₂⟩ := Filter.eventually_atTop.1 (herrlim.eventually (gt_mem_nhds hδloc))
    refine ⟨max P P₂,le_max_left _ _,?_⟩
    intro p hp hp₂ κ
    have hxx := hloc (G p hp κ)
      (fun x hx => (hclose p hp κ x hx).trans_lt
        (hP₂ p ((le_max_right _ _).trans hp₂)))
      (X p hp κ) (ball_subset_closedBall (hXmem p hp κ)) (hXzero p hp κ)
    have hconf : ‖(Ξ p hp κ : Fin N → E)-ξstar‖ ≤
        (‖e.toContinuousLinearMap‖+1)*‖X p hp κ-a‖ := by
      have heq : (Ξ p hp κ : Fin N → E)-ξstar = e (X p hp κ-a) := by
        simp [Ξ,a,map_sub]
      rw [heq]
      exact (e.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have heps : Bnorm*(ε/Bnorm) = ε := mul_div_cancel₀ ε hBnorm.ne'
    have htarget : Bnorm*‖X p hp κ-a‖ < ε :=
      (mul_lt_mul_of_pos_left hxx hBnorm).trans_eq heps
    constructor
    · apply lt_of_le_of_lt _ htarget
      exact hconf.trans ((le_mul_of_one_le_left (by positivity) hKn).trans_eq
        (by dsimp [Bnorm]; ring))
    · apply lt_of_le_of_lt _ htarget
      exact ((hNorm _ _).trans (mul_le_mul_of_nonneg_left hconf (by linarith))).trans_eq
        (by dsimp [Bnorm]; ring)

end PlanarArxiv.Construction
