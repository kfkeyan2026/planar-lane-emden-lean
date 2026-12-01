import LinearBarrierAbsorption
import PaperBarrierConstruction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
open scoped NNReal
noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearBarrier RadialPower.ProjectedLinear
open PlanarPDE.NormalizedBoundary BoundaryGeometry.HolderGeometry
open Residual Matching Geometric ProjectionCell MatchingGreen ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
theorem uniform_barrier_from_power_majorant {Ω : Set Plane} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    (n : ℕ) {m σ A : ℝ} (hσ : 0<σ) (hm : 2 + σ < m) (hA : 0≤A) :
    ∃ (w : Plane→ℝ) (R U c P : ℝ),1≤R ∧ 0<U ∧ 0<c ∧ 0<P ∧
      ContDiffOn ℝ 2 w (closure Ω) ∧ IsH01Poisson Ω (fun _=>1) w ∧
      EqOn w (fun _=>0) (frontier Ω) ∧
      ∀p : ℝ,P≤p→∀(δ : Fin n→ℝ) (ξ : Fin n→Plane), (∀i,0<δ i)→
      ∀(Q q : Plane→ℝ),(∀x∈Ω,0≤Q x)→
        (∀x∈Ω,Q x≤A*(∑i,Residual.potentialBubbleTail m (δ i) (ξ i) x)+q x)→
        (∀x∈Ω,q x≤1/p)→∀x∈exteriorDomain Ω R δ ξ,
          ContDiffAt ℝ 2 (barrier w σ R δ ξ) x ∧
          1≤barrier w σ R δ ξ x ∧ barrier w σ R δ ξ x≤U ∧
          c*Residual.residualWeight σ δ ξ x≤
            -Laplacian.laplacian (barrier w σ R δ ξ) x-Q x*barrier w σ R δ ξ x := by
  obtain ⟨w,U,hU,hw,hP,hz,hbase⟩ := exists_barrier_base hΩ hΩb hgraph hholder hα hα1 n
  have hlim : Tendsto (fun R : ℝ=>A*U*R^(-(m-2))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=A*U)).mul
      (tendsto_rpow_neg_atTop (by linarith : 0 < m-2))
  have hev : ∀ᶠ R : ℝ in atTop,1≤R ∧ A*U*R^(-(m-2))≤σ^2/2 := by
    filter_upwards [eventually_ge_atTop (1:ℝ),hlim.eventually
      (gt_mem_nhds (by positivity : (0:ℝ)<σ^2/2))] with R hR hs
    exact ⟨hR,hs.le⟩
  obtain ⟨R,hR,hs⟩ := hev.exists
  refine ⟨w,R,U,min 1 (σ^2)/2,2*U+1,hR,hU,by positivity,by positivity,hw,hP,hz,?_⟩
  intro p hp δ ξ hδ Q q hQ hmajor hq x hx
  have hb := hbase σ R δ ξ hσ.le (zero_lt_one.trans_le hR) hδ x hx
  refine ⟨hb.1,hb.2.1,hb.2.2.1,?_⟩
  have hp0 : 0<p := by linarith
  have hh : U*(q x)≤1/2 := by
    have h1 := mul_le_mul_of_nonneg_left (hq x hx.1) hU.le
    have h2 : U/p≤1/2 := (div_le_iff₀ hp0).mpr (by linarith)
    calc
      U*q x ≤ U*(1/p) := h1
      _ = U/p := by ring
      _ ≤ 1/2 := h2
  exact barrier_operator_lower hσ hm hR hδ (fun i=>(hx.2 i).le) hA hU.le
    hb.2.2.1 (hQ x hx.1) (hmajor x hx.1) hs hh hb.2.2.2

end PlanarArxiv.Construction
