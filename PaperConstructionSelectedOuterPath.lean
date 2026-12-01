import PaperConstructionSelectedOuter
import ReducedCanonicalOuterCoefficientContinuity

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal outer profile along any ratio path uses the limiting ratio's
coefficients. Convergence is uniform up to the original boundary away from
the limiting centers, for the identical already selected family. -/
theorem SelectedOuterLimit.path_outer_C1
    {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
    {hgraph : ∀ x ∈ frontier Ω,C2GraphBoundaryAt Ω x}
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ ρ H Cg m η M Cc P : ℝ} {χ : ℝ → ℝ} {K : Set (Fin N → E)}
    {A : (p : ℝ) → P≤p → ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K}
    {Ξ : (p : ℝ) → P≤p → Icc k₀ k₁ → K} {ξstar : Fin N → E}
    (h : SelectedOuterLimit A Ξ ξstar) (hk₀ : 0<k₀) (hstar : ∀ i,ξstar i∈Ω)
    {p : ℕ → ℝ} (hp : ∀ k,P≤p k) (hpl : Tendsto p atTop atTop)
    (κ : ℕ → Icc k₀ k₁) {κ₀ : ℝ} (hκ : Tendsto (fun k => (κ k : ℝ)) atTop (𝓝 κ₀))
    {r : ℝ} (hr : 0<r) (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ k in atTop,
      let eU := fun x : E => p k*(A (p k) (hp k)).correctedU (κ k,Ξ (p k) (hp k) (κ k)) x-
        ∑ i,canonicalOuterCoefficientU κ₀*canonicalGreen hΩ hb hgraph (x,ξstar i)
      let eV := fun x : E => p k*(A (p k) (hp k)).correctedV (κ k,Ξ (p k) (hp k) (κ k)) x-
        ∑ i,canonicalOuterCoefficientV κ₀*canonicalGreen hΩ hb hgraph (x,ξstar i)
      ∀ x∈closure Ω,(∀ i,r≤‖x-ξstar i‖) →
        ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
        ∀ n : ℕ,n≤1 → ‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+
          ‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖<ε := by
  have hκI : κ₀∈Icc k₀ k₁ := isClosed_Icc.mem_of_tendsto hκ
    (Eventually.of_forall fun k => (κ k).property)
  have hκw : Tendsto (fun k => (κ k : ℝ)) atTop (𝓝[Icc k₀ k₁] κ₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hκ,Eventually.of_forall fun k => (κ k).property⟩
  have hc := canonical_outer_coefficients_continuousOn_compact (k₁ := k₁) hk₀
  have hUcoef : Tendsto (fun k => canonicalOuterCoefficientU (κ k)-canonicalOuterCoefficientU κ₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using (Filter.Tendsto.comp (hc.1 κ₀ hκI) hκw).sub_const (canonicalOuterCoefficientU κ₀)
  have hVcoef : Tendsto (fun k => canonicalOuterCoefficientV (κ k)-canonicalOuterCoefficientV κ₀) atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_self] using (Filter.Tendsto.comp (hc.2 κ₀ hκI) hκw).sub_const (canonicalOuterCoefficientV κ₀)
  have hT : IsCompact (range ξstar) := (finite_range ξstar).isCompact
  have hTΩ : range ξstar ⊆ Ω := by rintro x ⟨i,rfl⟩; exact hstar i
  obtain ⟨B,_hB,hgreen⟩ := (canonicalGreen_closed_compact_jets hΩ hb hgraph hholder hα₀ hα₀1 hT hTΩ hr).1
  let err := fun k => (N : ℝ)*B*(|canonicalOuterCoefficientU (κ k)-canonicalOuterCoefficientU κ₀|+
    |canonicalOuterCoefficientV (κ k)-canonicalOuterCoefficientV κ₀|)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err,abs_zero,add_zero,mul_zero] using
      (hUcoef.abs.add hVcoef.abs).const_mul ((N : ℝ)*B)
  obtain ⟨Q,_hPQ,houter⟩ := h.outer_C1 r hr (ε/2) (by positivity)
  filter_upwards [hpl.eventually (eventually_ge_atTop Q),
    herr.eventually (gt_mem_nhds (show 0<ε/2 by positivity))] with k hkQ hkerr
  intro eU eV x hx hfar
  let a := A (p k) (hp k)
  let t := (κ k,Ξ (p k) (hp k) (κ k))
  let G := fun i (y : E) => canonicalGreen hΩ hb hgraph (y,ξstar i)
  let du := fun _ : Fin N => canonicalOuterCoefficientU (κ k)-canonicalOuterCoefficientU κ₀
  let dv := fun _ : Fin N => canonicalOuterCoefficientV (κ k)-canonicalOuterCoefficientV κ₀
  let f := fun y : E => p k*a.correctedU t y-∑ i,canonicalOuterCoefficientU (κ k)*G i y
  let g := fun y : E => p k*a.correctedV t y-∑ i,canonicalOuterCoefficientV (κ k)*G i y
  let u := fun y : E => ∑ i,du i*G i y
  let v := fun y : E => ∑ i,dv i*G i y
  have hh := houter (p k) (hp k) hkQ (κ k) x hx hfar
  change ContDiffWithinAt ℝ 1 f (closure Ω) x ∧ ContDiffWithinAt ℝ 1 g (closure Ω) x ∧
    ∀ n : ℕ,n≤1 → ‖iteratedFDerivWithin ℝ n f (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ n g (closure Ω) x‖<ε/2 at hh
  have hg i := hgreen (ξstar i) (mem_range_self i) x hx (hfar i)
  have huniq := finite_C2_uniqueDiffOn_closure hΩ hgraph
  have hu := finite_coefficient_within_jet_bound huniq hx du G
    (fun i => (hg i).1) (fun i n hn => (hg i).2 n hn)
  have hv := finite_coefficient_within_jet_bound huniq hx dv G
    (fun i => (hg i).1) (fun i n hn => (hg i).2 n hn)
  have heU : eU=fun y => f y+u y := by
    funext y
    simp only [eU,f,u,du,G,a,t,sub_mul,Finset.sum_sub_distrib]
    ring
  have heV : eV=fun y => g y+v y := by
    funext y
    simp only [eV,g,v,dv,G,a,t,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [heU,heV]
  refine ⟨hh.1.add hu.1,hh.2.1.add hv.1,?_⟩
  intro n hn
  have hn' : (n : ℕ∞ω)≤1 := by exact_mod_cast hn
  rw [fun_iteratedFDerivWithin_add_apply (hh.1.of_le hn') (hu.1.of_le hn') huniq hx,
    fun_iteratedFDerivWithin_add_apply (hh.2.1.of_le hn') (hv.1.of_le hn') huniq hx]
  have hbnd : ‖iteratedFDerivWithin ℝ n u (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ n v (closure Ω) x‖≤err k := by
    apply (add_le_add (hu.2 n hn) (hv.2 n hn)).trans_eq
    simp only [du,dv,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,err]
    ring
  have h1 := norm_add_le (iteratedFDerivWithin ℝ n f (closure Ω) x) (iteratedFDerivWithin ℝ n u (closure Ω) x)
  have h2 := norm_add_le (iteratedFDerivWithin ℝ n g (closure Ω) x) (iteratedFDerivWithin ℝ n v (closure Ω) x)
  have h3 := hh.2.2 n hn
  linarith

end PlanarArxiv.Construction
