import PaperKSGreenBall

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary
open scoped Topology ENNReal
namespace PlanarArxiv.GreenOperator
local notation "E" => PlanarPDE.Plane

/-- The half-peak source lower bound is applied to the original positive
solution, through its proved actual Green representation. -/
theorem solution_peak_ball_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 0<p) (hq : 0<q) (Z : Solution D p q)
    {ξ : E} {δ r : ℝ} (hδ : 0<δ) (hr : 0<r) (hrδ : r≤δ)
    (hin : closedBall ξ (2*δ)⊆D.region)
    (hsource : ∀y∈ball ξ r,(peak D Z.v)^p/2 ≤ (Z.v y)^p) :
    ((peak D Z.v)^p*r^2/4)*Real.log (δ/r) ≤ peak D Z.u := by
  have hξ : ξ∈D.region := hin (mem_closedBall_self (by positivity))
  have hN := peak_pos D Z.continuous_v Z.positive_v
  calc
    _ = (((peak D Z.v)^p/2)*r^2/2)*Real.log (δ/r) := by ring
    _ ≤ potential D hg (fun y=>(Z.v y)^p) ξ := potential_center_ball_lower D hg hδ hr hrδ hin
      (Z.continuous_v.rpow_const (fun _ _=>Or.inr hp.le))
      (fun y hy=>Real.rpow_nonneg (Z.positive_v y hy).le p)
      (by positivity) hsource
    _ = Z.u ξ := ((solution_green_identity D hg hp hq Z).1 (subset_closure hξ)).symm
    _ ≤ peak D Z.u := le_peak D Z.continuous_u (subset_closure hξ)

/-- Substituting the actual near-peak radius gives the cross-logarithmic
inequality without a regular-part or source-budget offset. -/
theorem cross_log_lower_of_radius {p q M N δ τ r : ℝ}
    (hp : 0<p) (hM : 0<M) (hN : 0<N) (hδ : 0<δ) (hτ : 0<τ)
    (hradius : r^2=τ*N/(p*M^q))
    (hball : (N^p*r^2/4)*Real.log (δ/r) ≤ M) :
    (τ/(8*p))*N^(p+1)/M^q*Real.log ((δ^2/τ)*p*M^q/N) ≤ M ∧
    ((τ/8)/p)*Real.log ((δ^2/τ)*p*M^q/N) ≤ M*M^q/N^(p+1) := by
  have hMq : 0<M^q := Real.rpow_pos_of_pos hM q
  have hNp : 0<N^(p+1) := Real.rpow_pos_of_pos hN (p+1)
  have heq : (δ^2/τ)*p*M^q/N=(δ/r)^2 := by
    rw [div_pow,hradius]
    field_simp
  have hlog : Real.log ((δ^2/τ)*p*M^q/N)=2*Real.log (δ/r) := by
    rw [heq,Real.log_pow]
    norm_num
  have hcoeff : (τ/(8*p))*N^(p+1)/M^q*Real.log ((δ^2/τ)*p*M^q/N)=
      (N^p*r^2/4)*Real.log (δ/r) := by
    rw [hlog,hradius,Real.rpow_add hN,Real.rpow_one]
    field_simp
    ring
  have hlower := hcoeff.symm ▸ hball
  refine ⟨hlower,?_⟩
  have hm := mul_le_mul_of_nonneg_right hlower (div_nonneg hMq.le hNp.le)
  convert! hm using 1 <;> field_simp

/-- One of the two KS cross-log inputs, with the true component maxima
and the genuine local nonlinear source; the other is obtained by exchange. -/
theorem solution_cross_log_lower (D : Domain)
    (hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {p q : ℝ} (hp : 0<p) (hq : 0<q) (Z : Solution D p q)
    {ξ : E} {δ τ r : ℝ} (hδ : 0<δ) (hτ : 0<τ) (hr : 0<r) (hrδ : r≤δ)
    (hin : closedBall ξ (2*δ)⊆D.region)
    (hradius : r^2=τ*peak D Z.v/(p*(peak D Z.u)^q))
    (hsource : ∀y∈ball ξ r,(peak D Z.v)^p/2 ≤ (Z.v y)^p) :
    ((τ/8)/p)*Real.log ((δ^2/τ)*p*(peak D Z.u)^q/peak D Z.v) ≤
      peak D Z.u*(peak D Z.u)^q/(peak D Z.v)^(p+1) := by
  exact (cross_log_lower_of_radius hp (peak_pos D Z.continuous_u Z.positive_u)
    (peak_pos D Z.continuous_v Z.positive_v) hδ hτ hradius
    (solution_peak_ball_lower D hg hp hq Z hδ hr hrδ hin hsource)).2

end PlanarArxiv.GreenOperator
