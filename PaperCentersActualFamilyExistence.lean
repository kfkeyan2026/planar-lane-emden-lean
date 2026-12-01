import CentersNondegenerateZero
import CentersCoordinatePullback
import PaperCentersActualRate
import ReducedCenterConfigurationNorm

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
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A continuous actual reduced family with its established uniform force
error has genuine zeros near a nondegenerate critical configuration. The
existence step uses Brouwer; no zero or degree conclusion is assumed. -/
theorem actual_reduced_family_nondegenerate_existence {N : ℕ} [NeZero N]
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
    (L : (Fin N → E) ≃L[ℝ] (Fin N → E))
    (hHess : HasFDerivAt (canonicalInteractionGradient hΩ hb hgraph) L.toContinuousLinearMap ξstar)
    (hcrit : canonicalInteractionGradient hΩ hb hgraph ξstar = 0) :
    ∃ (P C : ℝ) (hPP₀ : P₀ ≤ P), 0 < P ∧ 0 < C ∧
      ∀ p (hp : P ≤ p), ∀ κ : Icc k₀ k₁, ∃ ξ : K,
        (∀ i, (A p (hPP₀.trans hp)).force (κ,ξ) i = 0) ∧
        (∀ j, (A p (hPP₀.trans hp)).c (κ,ξ) j = 0) ∧
        ‖(ξ : Fin N → E)-ξstar‖ ≤ C*Real.log p/p ∧
        ‖WithLp.toLp 2 (ξ : Fin N → E)-WithLp.toLp 2 ξstar‖ ≤ C*Real.log p/p := by
  classical
  let e := configurationCoordinates N
  let a := e.symm ξstar
  let F := fun x => e.symm (canonicalInteractionGradient hΩ hb hgraph (e x))
  have hFa : F a = 0 := by simp [F,a,hcrit]
  have hFD : HasFDerivAt F ((e.trans L).trans e.symm).toContinuousLinearMap a :=
    coordinateConjugate_hasFDerivAt e L (by simpa [a] using hHess)
  have ha : a ∈ e ⁻¹' interior K := by simpa [a] using hξstar
  have ho : IsOpen (e ⁻¹' interior K) := isOpen_interior.preimage e.continuous
  obtain ⟨r,hr,hrball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
  obtain ⟨R,B,ε₀,hR,hRr,hB,hε₀,hstable⟩ :=
    nondegenerate_zero_stable_within ((e.trans L).trans e.symm) hFa hFD (r/2) (by positivity)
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
  obtain ⟨P₁,hP₁⟩ := Filter.eventually_atTop.1 (herrlim.eventually (gt_mem_nhds hε₀))
  obtain ⟨Knorm,hKn,hNorm⟩ := configuration_euclidean_norm_bound N
  let P := max P₀ (max 1 P₁)
  have hPP₀ : P₀ ≤ P := le_max_left _ _
  let C : ℝ := Knorm*(‖e.toContinuousLinearMap‖+1)*B*Bcoord*D
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨P,C,hPP₀,hP₀.trans_le hPP₀,hC,?_⟩
  intro p hp κ
  have hp0 : P₀ ≤ p := hPP₀.trans hp
  have hp1 : 1 ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hppos : 0 < p := zero_lt_one.trans_le hp1
  have hpP₁ : P₁ ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hlog : 0 ≤ Real.log p := Real.log_nonneg hp1
  have hraw : 0 ≤ D*Real.log p/p := by positivity
  have herr : 0 ≤ err p := by dsimp [err]; positivity
  let g : K → (Fin N → E) := fun ξ => (A p hp0).normalizedForce (κ,ξ)
  let G := coordinatePullback e base g
  have hg : Continuous g := (hA p hp0).1.comp (continuous_const.prodMk continuous_id)
  have hG : ContinuousOn G (closedBall a R) := coordinatePullback_continuousOn e base hg hBK
  have hclose : ∀ x ∈ closedBall a R, ‖G x-F x‖ ≤ err p := by
    intro x hx
    have hmem : e x ∈ K := hBK ⟨x,hx,rfl⟩
    have hc : ‖g ⟨e x,hmem⟩-canonicalInteractionGradient hΩ hb hgraph (e x)‖ ≤ D*Real.log p/p := by
      apply (pi_norm_le_iff_of_nonneg hraw).2
      intro i
      exact ((hA p hp0).2.1 (κ,⟨e x,hmem⟩) i).1
    exact (coordinatePullback_error_bound e base g _ hmem hc).trans
      (mul_le_mul_of_nonneg_right hEc hraw)
  obtain ⟨⟨x,hx,hzero⟩,hlocal⟩ := hstable G (err p) herr (hP₁ p hpP₁) hG hclose
  have hxC := ball_subset_closedBall hx
  have hmem : e x ∈ K := hBK ⟨x,hxC,rfl⟩
  let ξ : K := ⟨e x,hmem⟩
  have hnzero : g ξ = 0 := (coordinatePullback_eq_zero_iff e base g hmem).1 hzero
  have hfzero : ∀ i, (A p hp0).force (κ,ξ) i = 0 := by
    intro i
    have hn : (A p hp0).normalizedForce (κ,ξ) i = 0 := congrFun hnzero i
    have hcpos : 0 < p^2/(canonicalOuterCoefficientU κ*canonicalOuterCoefficientV κ) :=
      div_pos (sq_pos_of_pos hppos) ((hA p hp0).2.2 (κ,ξ))
    exact (smul_eq_zero.mp hn).resolve_left hcpos.ne'
  have hrx : ‖x-a‖ ≤ B*err p := hlocal x hxC hzero
  have hconf : ‖(ξ : Fin N → E)-ξstar‖ ≤ (‖e.toContinuousLinearMap‖+1)*B*err p := by
    have heq : (ξ : Fin N → E)-ξstar = e (x-a) := by simp [ξ,a,map_sub]
    rw [heq]
    calc
      _ ≤ ‖e.toContinuousLinearMap‖*‖x-a‖ := e.toContinuousLinearMap.le_opNorm _
      _ ≤ (‖e.toContinuousLinearMap‖+1)*(B*err p) := by gcongr; linarith
      _ = _ := by ring
  have hConfEucl : ‖WithLp.toLp 2 (ξ : Fin N → E)-WithLp.toLp 2 ξstar‖ ≤
      Knorm*((‖e.toContinuousLinearMap‖+1)*B*err p) :=
    (hNorm _ _).trans (mul_le_mul_of_nonneg_left hconf (by linarith))
  have hConf : ‖(ξ : Fin N → E)-ξstar‖ ≤ Knorm*((‖e.toContinuousLinearMap‖+1)*B*err p) :=
    hconf.trans (le_mul_of_one_le_left (by positivity) hKn)
  have hfinal : Knorm*((‖e.toContinuousLinearMap‖+1)*B*err p) = C*Real.log p/p := by
    dsimp [C,err]
    ring
  refine ⟨ξ,hfzero,?_,hConf.trans_eq hfinal,hConfEucl.trans_eq hfinal⟩
  intro j
  exact (((hA p hp0).2.1 (κ,ξ) j.1).2.mp (hfzero j.1)) j.2

end PlanarArxiv.Construction
