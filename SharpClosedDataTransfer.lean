import SharpEquationBridge
import ProjectionPoissonAETransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem ContinuousPrescribedCoupledSolution.congr {ι:Type*} [Fintype ι]
    {Ω:Set E} (hΩ:IsOpen Ω) {a b:E→ℝ} {q:ι→E→ℝ}
    {f g u v f' g' u' v':E→ℝ} {c r:ι→ℝ}
    (h:ContinuousPrescribedCoupledSolution Ω a b q f g u v c r)
    (hf:EqOn f f' (closure Ω)) (hg:EqOn g g' (closure Ω))
    (hu:EqOn u u' (closure Ω)) (hv:EqOn v v' (closure Ω)) :
    ContinuousPrescribedCoupledSolution Ω a b q f' g' u' v' c r := by
  have huAE:u =ᵐ[volume.restrict Ω] u':=by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact hu (subset_closure hx)
  have hvAE:v =ᵐ[volume.restrict Ω] v':=by
    filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
    exact hv (subset_closure hx)
  refine ⟨h.hu.congr (fun x hx=>(hu hx).symm),h.hv.congr (fun x hx=>(hv hx).symm),?_,?_,?_⟩
  · apply isH01Poisson_source_congr hΩ (h.hPu.congr_ae huAE)
    intro x hx
    dsimp only
    rw [hf (subset_closure hx),hv (subset_closure hx)]
  · apply isH01Poisson_source_congr hΩ (h.hPv.congr_ae hvAE)
    intro x hx
    dsimp only
    rw [hg (subset_closure hx),hu (subset_closure hx)]
  · intro i
    calc
      (∫x in Ω,q i x*(u' x+v' x))=(∫x in Ω,q i x*(u x+v x)):=by
        apply integral_congr_ae
        filter_upwards [huAE,hvAE] with x hx hy
        rw [hx,hy]
      _=r i:=h.horth i

theorem closedDatumExtension_datum_eqOn {Ω:Set E} (hb:Bornology.IsBounded Ω)
    (f:E→ℝ) (hf:ContinuousOn f (closure Ω)) :
    EqOn (closedDatumExtension (closedContinuousDatum hb f hf)) f (closure Ω) := by
  intro x hx
  rw [closedDatumExtension_apply _ x hx]
  rfl

end RadialPower.ProjectedLinear
namespace RadialPower.LinearInverse.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

theorem sharpSolution_to_closed
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) {χ:ℝ→ℝ}
    {f g u v:E→ℝ} {c r:Fin N×Fin 2→ℝ}
    (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω))
    (hs:d.SharpSolution z χ f g u v c r) :
    d.SharpSolution z χ
      (closedDatumExtension (closedContinuousDatum hb f hf))
      (closedDatumExtension (closedContinuousDatum hb g hg))
      (closedDatumExtension (closedContinuousDatum hb u hs.hu))
      (closedDatumExtension (closedContinuousDatum hb v hs.hv)) c r :=
  hs.congr hΩ (closedDatumExtension_datum_eqOn hb f hf).symm
    (closedDatumExtension_datum_eqOn hb g hg).symm
    (closedDatumExtension_datum_eqOn hb u hs.hu).symm
    (closedDatumExtension_datum_eqOn hb v hs.hv).symm

/-- Closed-space uniqueness gives literal uniqueness of every continuous
weak solution, including arbitrary representatives and the same multipliers. -/
theorem sharp_closed_uniqueness_transfer
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z f u:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (χ:ℝ→ℝ)
    (c r:Fin N×Fin 2→ℝ)
    (hunique:∀u':(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀c',
      d.SharpSolution z χ (closedDatumExtension f.1) (closedDatumExtension f.2)
        (closedDatumExtension u'.1) (closedDatumExtension u'.2) c' r→u'=u ∧ c'=c) :
    ∀u' v' c',d.SharpSolution z χ (closedDatumExtension f.1) (closedDatumExtension f.2)
      u' v' c' r→
      EqOn u' (closedDatumExtension u.1) (closure Ω) ∧
      EqOn v' (closedDatumExtension u.2) (closure Ω) ∧ c'=c := by
  intro u' v' c' hs
  let uc:=(closedContinuousDatum hb u' hs.hu,closedContinuousDatum hb v' hs.hv)
  have ht:d.SharpSolution z χ (closedDatumExtension f.1) (closedDatumExtension f.2)
      (closedDatumExtension uc.1) (closedDatumExtension uc.2) c' r:=
    hs.congr hΩ (fun _ _=>rfl) (fun _ _=>rfl)
      (closedDatumExtension_datum_eqOn hb u' hs.hu).symm
      (closedDatumExtension_datum_eqOn hb v' hs.hv).symm
  obtain ⟨he,hc⟩:=hunique uc c' ht
  refine ⟨?_,?_,hc⟩
  · intro x hx
    have hh:=congrArg (fun t:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)=>t.1 ⟨x,hx⟩) he
    simpa only [uc,closedContinuousDatum_apply,closedDatumExtension_apply _ x hx] using hh
  · intro x hx
    have hh:=congrArg (fun t:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)=>t.2 ⟨x,hx⟩) he
    simpa only [uc,closedContinuousDatum_apply,closedDatumExtension_apply _ x hx] using hh

end RadialPower.LinearInverse.ActualLinearBackground
