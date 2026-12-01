import LocalDefectExactIdentity
import NecessaryScaledRadius

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual sequence data preceding the three local hypotheses in
Assumption B.3. No mass, defect or amplitude limits are fields. -/
structure PositiveLocalSequence (D : PlanarPDE.Domain) where
  p : ℕ → ℝ
  q : ℕ → ℝ
  δ : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  ξ : ℕ → E
  ρ : ℝ
  p_pos : ∀ n,0<p n
  q_pos : ∀ n,0<q n
  δ_pos : ∀ n,0<δ n
  A_pos : ∀ n,0<A n
  B_pos : ∀ n,0<B n
  ρ_pos : 0<ρ
  solution : ∀ n,PlanarPDE.Solution D (p n) (q n)
  interior : ∀ n,closedBall (ξ n) (2*ρ) ⊆ D.region
  balance_u : ∀ n,(δ n)^2*q n*(B n)^(p n)/A n=1
  balance_v : ∀ n,(δ n)^2*p n*(A n)^(q n)/B n=1
  p_tendsto : Tendsto p atTop atTop
  q_tendsto : Tendsto q atTop atTop
  δ_tendsto : Tendsto δ atTop (𝓝 0)

namespace PositiveLocalSequence
variable {D : PlanarPDE.Domain}

def U (s : PositiveLocalSequence D) (n : ℕ) (y : E) : ℝ :=
  s.q n*((s.solution n).u (s.ξ n+s.δ n • y)/s.A n-1)
def V (s : PositiveLocalSequence D) (n : ℕ) (y : E) : ℝ :=
  s.p n*((s.solution n).v (s.ξ n+s.δ n • y)/s.B n-1)
def f (s : PositiveLocalSequence D) (n : ℕ) (y : E) : ℝ :=
  (1+s.V n y/s.p n)^(s.p n)
def g (s : PositiveLocalSequence D) (n : ℕ) (y : E) : ℝ :=
  (1+s.U n y/s.q n)^(s.q n)
def radius (s : PositiveLocalSequence D) (n : ℕ) : ℝ := s.ρ/s.δ n
def logScale (s : PositiveLocalSequence D) (n : ℕ) : ℝ := Real.log (1/s.δ n)
def massU (s : PositiveLocalSequence D) (n : ℕ) : ℝ :=
  (∫ y in ball (0 : E) (s.radius n),s.f n y)/(2*Real.pi)
def massV (s : PositiveLocalSequence D) (n : ℕ) : ℝ :=
  (∫ y in ball (0 : E) (s.radius n),s.g n y)/(2*Real.pi)
def boundaryU (s : PositiveLocalSequence D) (n : ℕ) : ℝ :=
  ((∫ θ in -Real.pi..Real.pi,(s.solution n).u (physicalCircle (s.ξ n) s.ρ θ))/
    (2*Real.pi))/s.A n
def boundaryV (s : PositiveLocalSequence D) (n : ℕ) : ℝ :=
  ((∫ θ in -Real.pi..Real.pi,(s.solution n).v (physicalCircle (s.ξ n) s.ρ θ))/
    (2*Real.pi))/s.B n
def logMomentU (s : PositiveLocalSequence D) (n : ℕ) : ℝ :=
  ∫ y in ball (0 : E) (s.radius n),Real.log ‖y‖*s.f n y
def logMomentV (s : PositiveLocalSequence D) (n : ℕ) : ℝ :=
  ∫ y in ball (0 : E) (s.radius n),Real.log ‖y‖*s.g n y

theorem local_interior (s : PositiveLocalSequence D) (n : ℕ) :
    closedBall (s.ξ n) s.ρ ⊆ D.region :=
  (closedBall_subset_closedBall (by linarith [s.ρ_pos])).trans (s.interior n)

theorem scales_diverge (s : PositiveLocalSequence D) :
    Tendsto s.logScale atTop atTop ∧ Tendsto s.radius atTop atTop ∧
    (∀ᶠ n in atTop,(1 : ℝ) ≤ radius s n) ∧
    (∀ᶠ n in atTop,Real.log (s.radius n)≤2*s.logScale n) :=
  shrinking_scale_log_and_radius s.δ_pos s.δ_tendsto s.ρ_pos

theorem actual_normalized_pde (s : PositiveLocalSequence D) (n : ℕ) :
    ∀ y∈closedBall (0 : E) (s.radius n),
      0<1+s.U n y/s.q n ∧ 0<1+s.V n y/s.p n ∧
      -Laplacian.laplacian (s.U n) y=s.f n y ∧
      -Laplacian.laplacian (s.V n) y=s.g n y := by
  obtain ⟨_,hi,_,_,he⟩ := actual_local_normalized_system (s.solution n)
    (s.p_pos n) (s.q_pos n) s.ρ_pos (s.δ_pos n) (s.A_pos n) (s.B_pos n)
    (s.local_interior n) (s.balance_u n) (s.balance_v n)
  intro y hy
  exact he y (hi hy)

theorem local_integrals_finite (s : PositiveLocalSequence D) (n : ℕ) :
    IntegrableOn (s.f n) (ball (0 : E) (s.radius n)) ∧
    IntegrableOn (fun y => Real.log ‖y‖*s.f n y) (ball (0 : E) (s.radius n)) ∧
    IntegrableOn (s.g n) (ball (0 : E) (s.radius n)) ∧
    IntegrableOn (fun y => Real.log ‖y‖*s.g n y) (ball (0 : E) (s.radius n)) ∧
    IntervalIntegrable (fun θ => (s.solution n).u (physicalCircle (s.ξ n) s.ρ θ))
      volume (-Real.pi) Real.pi ∧
    IntervalIntegrable (fun θ => (s.solution n).v (physicalCircle (s.ξ n) s.ρ θ))
      volume (-Real.pi) Real.pi := by
  obtain ⟨hf,hlf,hg,hlg,hu,hv,_,_⟩ := exact_local_defects (s.solution n)
    (s.p_pos n) (s.q_pos n) s.ρ_pos (s.δ_pos n) (s.A_pos n) (s.B_pos n)
    (s.local_interior n) (s.balance_u n) (s.balance_v n)
  exact ⟨hf,hlf,hg,hlg,hu,hv⟩

theorem actual_boundary_green (s : PositiveLocalSequence D) (n : ℕ) :
    s.q n+s.U n 0=s.q n*s.boundaryU n+s.massU n*(s.logScale n+Real.log s.ρ)-
      s.logMomentU n/(2*Real.pi) ∧
    s.p n+s.V n 0=s.p n*s.boundaryV n+s.massV n*(s.logScale n+Real.log s.ρ)-
      s.logMomentV n/(2*Real.pi) := by
  obtain ⟨_,_,_,_,_,_,hu,hv⟩ := exact_local_defects (s.solution n)
    (s.p_pos n) (s.q_pos n) s.ρ_pos (s.δ_pos n) (s.A_pos n) (s.B_pos n)
    (s.local_interior n) (s.balance_u n) (s.balance_v n)
  change s.q n = s.massU n*s.logScale n+
    (s.q n/s.A n*((∫ θ in -Real.pi..Real.pi,
      (s.solution n).u (physicalCircle (s.ξ n) s.ρ θ))/(2*Real.pi))-
      s.U n 0+s.massU n*Real.log s.ρ-s.logMomentU n/(2*Real.pi)) at hu
  change s.p n = s.massV n*s.logScale n+
    (s.p n/s.B n*((∫ θ in -Real.pi..Real.pi,
      (s.solution n).v (physicalCircle (s.ξ n) s.ρ θ))/(2*Real.pi))-
      s.V n 0+s.massV n*Real.log s.ρ-s.logMomentV n/(2*Real.pi)) at hv
  dsimp only [boundaryU,boundaryV]
  simp only [div_eq_mul_inv] at hu hv ⊢
  constructor
  · linear_combination hu
  · linear_combination hv

end PositiveLocalSequence
end RadialPower.LocalDefects
