import NonlinearExteriorChartCutoffs
import ProjectionClassicalReturnEstimate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace RadialPower.NonlinearFixedPoint
open ProjectedLinear ProjectionBoundaryGeometry ProjectionBoundaryRegularity ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HP" => ProjectionBoundaryRegularity.UpperHalfPlane

namespace ExteriorLocalChart
variable {Ω:Set E} {x:E} {S:ℝ}

theorem chart_contDiff_three (d:ExteriorLocalChart Ω x S):
    ContDiff ℝ 3 d.chart ∧ ContDiff ℝ 3 d.chart.symm:=by
  have hτ:ContDiff ℝ 3 d.τ:=d.hτ.of_le (by norm_num)
  exact ⟨(Rigid.chart_contDiff d.e d.a).comp (euclideanGraphLift_contDiff hτ),
    (euclideanGraphFlatten_contDiff hτ).comp (Rigid.chart_symm_contDiff d.e d.a)⟩

/-- Quantitative return from the actual closed half-ball to the original
function in its physical closure patch. The chart constant precedes the
function and its data size; both true first and second derivatives return. -/
theorem physical_return_uniform (d:ExteriorLocalChart Ω x S) {q:ℝ} (hq:2 < q):
    UniqueDiffOn ℝ (closure Ω∩d.patch) ∧
    ∃C:ℝ,0 < C ∧ ∀(v:E→ℝ)(N:ℝ),0 ≤ N→
      ClassicalHalfBallC2Bound q d.c (d.R/32) (v∘d.chart) N→
      ActualC2HolderBound (1-2/q) (closure Ω∩d.patch) v (C*N):=by
  have hr:0 < d.R/32:=by have :=d.hR; positivity
  have hrR:d.R/32 < d.R:=by have :=d.hR; linarith
  obtain ⟨hu,C,hC,hRet⟩:=classical_domain_patch_return_uniform d.chart
    d.chart_contDiff_three.1 d.chart_contDiff_three.2 d.hc hr hrR d.domain hq
  let U:=d.chart '' ball d.c (d.R/32)
  have hsub:d.patch⊆U:=by
    rintro y ⟨z,hz,rfl⟩
    exact ⟨z,ball_subset_ball (by have :=d.hR; linarith : d.R/64 ≤ d.R/32) hz,rfl⟩
  have he:(closure Ω∩U)∩d.patch=closure Ω∩d.patch:=by
    ext y
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,hsub h.2⟩,h.2⟩⟩
  have hu':UniqueDiffOn ℝ (closure Ω∩d.patch):=by
    rw [←he]
    exact hu.inter d.patch_open
  refine ⟨hu',C,hC,?_⟩
  intro v N hN hv
  have hfun:(v∘d.chart)∘d.chart.symm=v:=by
    funext y
    simp only [Function.comp_apply,Homeomorph.apply_symm_apply]
  have hh:=(hRet (v∘d.chart) N hN hv).inter_open d.patch_open
  rw [hfun] at hh
  change ActualC2HolderBound (1-2/q) ((closure Ω∩U)∩d.patch) v (C*N) at hh
  rwa [he] at hh

/-- The returned bound concerns the actual original within-jets on closure
Omega, not jets relative to a newly invented representative or chart domain. -/
theorem closed_jets_return_uniform (d:ExteriorLocalChart Ω x S) {q:ℝ} (hq:2 < q):
    ∃C:ℝ,0 < C ∧ ∀(v:E→ℝ)(N:ℝ),0 ≤ N→
      ClassicalHalfBallC2Bound q d.c (d.R/32) (v∘d.chart) N→
      ContDiffOn ℝ 2 v (closure Ω∩d.patch) ∧
      (∀y∈closure Ω∩d.patch,∀n:ℕ,n ≤ 2→
        ‖iteratedFDerivWithin ℝ n v (closure Ω) y‖ ≤ C*N) ∧
      ∀y∈closure Ω∩d.patch,∀z∈closure Ω∩d.patch,∀n:ℕ,n ≤ 2→
        ‖iteratedFDerivWithin ℝ n v (closure Ω) y-iteratedFDerivWithin ℝ n v (closure Ω) z‖ ≤
          C*N*dist y z^(1-2/q):=by
  obtain ⟨hu,C,hC,hRet⟩:=d.physical_return_uniform hq
  refine ⟨C,hC,?_⟩
  intro v N hN hv
  have hh:=hRet v N hN hv
  have hj:=hh.iterated_jets hu
  refine ⟨hh.1,?_,?_⟩
  · intro y hy n hn
    simpa only [iteratedFDerivWithin_inter_open d.patch_open hy.2] using hj.1 y hy n hn
  · intro y hy z hz n hn
    simpa only [iteratedFDerivWithin_inter_open d.patch_open hy.2,
      iteratedFDerivWithin_inter_open d.patch_open hz.2] using hj.2 y hy z hz n hn

/-- Inside the original open domain the same physical estimates are on
ordinary iterated derivatives. Boundary information remains in the previous
closed-domain theorem, without treating a zero extension as differentiable. -/
theorem ordinary_jets_return_uniform (d:ExteriorLocalChart Ω x S) (hΩ:IsOpen Ω)
    {q:ℝ} (hq:2 < q):
    ∃C:ℝ,0 < C ∧ ∀(v:E→ℝ)(N:ℝ),0 ≤ N→
      ClassicalHalfBallC2Bound q d.c (d.R/32) (v∘d.chart) N→
      ContDiffOn ℝ 2 v (Ω∩d.patch) ∧
      (∀y∈Ω∩d.patch,∀n:ℕ,n ≤ 2→‖iteratedFDeriv ℝ n v y‖ ≤ C*N) ∧
      ∀y∈Ω∩d.patch,∀z∈Ω∩d.patch,∀n:ℕ,n ≤ 2→
        ‖iteratedFDeriv ℝ n v y-iteratedFDeriv ℝ n v z‖ ≤ C*N*dist y z^(1-2/q):=by
  obtain ⟨hu,C,hC,hRet⟩:=d.physical_return_uniform hq
  refine ⟨C,hC,?_⟩
  intro v N hN hv
  have hh:=hRet v N hN hv
  have hj:=hh.iterated_jets hu
  have hsub:Ω∩d.patch⊆closure Ω∩d.patch:=inter_subset_inter_left _ subset_closure
  have hAt (y:E) (hy:y∈Ω∩d.patch):ContDiffAt ℝ 2 v y:=by
    apply hh.1.contDiffAt
    exact Filter.mem_of_superset ((hΩ.inter d.patch_open).mem_nhds hy) hsub
  have he (y:E) (hy:y∈Ω∩d.patch) (n:ℕ) (hn:n ≤ 2):
      iteratedFDerivWithin ℝ n v (closure Ω∩d.patch) y=iteratedFDeriv ℝ n v y:=
    iteratedFDerivWithin_eq_iteratedFDeriv hu ((hAt y hy).of_le (by exact_mod_cast hn)) (hsub hy)
  refine ⟨hh.1.mono hsub,?_,?_⟩
  · intro y hy n hn
    simpa only [he y hy n hn] using hj.1 y (hsub hy) n hn
  · intro y hy z hz n hn
    simpa only [he y hy n hn,he z hz n hn] using hj.2 y (hsub hy) z (hsub hz) n hn

end ExteriorLocalChart
end RadialPower.NonlinearFixedPoint
