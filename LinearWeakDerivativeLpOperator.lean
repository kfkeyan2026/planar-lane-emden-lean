import LinearWeakDerivativeClosedGraph
import ProjectionClassicalRepresentatives
import ProjectionNormalFluxRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace RadialPower.ProjectedLinear
open ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem weakPartial_Lp_unique {Ω : Set E} (hΩ : IsOpen Ω) {p : ℝ≥0∞}
    (hp : 1 ≤ p) {i : Fin 2} {u g h : Lp ℝ p (volume.restrict Ω)}
    (hg : DeGiorgi.HasWeakPartialDeriv i g u Ω)
    (hh : DeGiorgi.HasWeakPartialDeriv i h u Ω) : g = h := by
  apply Lp.ext
  exact hg.ae_eq hΩ hh ((Lp.memLp g).locallyIntegrable hp) ((Lp.memLp h).locallyIntegrable hp)

theorem weakPartial_Lp_add {Ω : Set E} [IsFiniteMeasure (volume.restrict Ω)]
    {p : ℝ≥0∞} (hp : 2 ≤ p) {i : Fin 2}
    {u v g h : Lp ℝ p (volume.restrict Ω)}
    (hu : DeGiorgi.HasWeakPartialDeriv i g u Ω)
    (hv : DeGiorgi.HasWeakPartialDeriv i h v Ω) :
    DeGiorgi.HasWeakPartialDeriv i
      (⇑(g+h : Lp ℝ p (volume.restrict Ω))) (⇑(u+v : Lp ℝ p (volume.restrict Ω))) Ω := by
  have hh := weakPartial_add_L2 hu hv
    ((Lp.memLp u).mono_exponent hp) ((Lp.memLp v).mono_exponent hp)
    ((Lp.memLp g).mono_exponent hp) ((Lp.memLp h).mono_exponent hp)
  exact ClassicalBridge.weakPartial_congr_ae hh (Lp.coeFn_add u v).symm (Lp.coeFn_add g h).symm

theorem weakPartial_Lp_smul {Ω : Set E} {p : ℝ≥0∞} {i : Fin 2}
    {u g : Lp ℝ p (volume.restrict Ω)}
    (hu : DeGiorgi.HasWeakPartialDeriv i g u Ω) (c : ℝ) :
    DeGiorgi.HasWeakPartialDeriv i
      (⇑(c • g : Lp ℝ p (volume.restrict Ω))) (⇑(c • u : Lp ℝ p (volume.restrict Ω))) Ω := by
  have hh : DeGiorgi.HasWeakPartialDeriv i (fun x => c*g x) (fun x => c*u x) Ω := by
    intro φ hφ hc hs
    simp_rw [mul_assoc,integral_const_mul]
    rw [hu φ hφ hc hs]
    ring
  exact ClassicalBridge.weakPartial_congr_ae hh (Lp.coeFn_smul c u).symm (Lp.coeFn_smul c g).symm

/-- Existence of actual Lp derivatives for every datum constructs a linear
derivative map. Linearity follows from distributional uniqueness. -/
def weakDerivativeLpLinearMap
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {Ω : Set E} (hΩ : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {p : ℝ≥0∞} (hp : 2 ≤ p) (i : Fin 2)
    (S : X →ₗ[ℝ] Lp ℝ p (volume.restrict Ω))
    (hex : ∀ x, ∃ g : Lp ℝ p (volume.restrict Ω),DeGiorgi.HasWeakPartialDeriv i g (S x) Ω) :
    X →ₗ[ℝ] Lp ℝ p (volume.restrict Ω) where
  toFun x := (hex x).choose
  map_add' x y := by
    apply weakPartial_Lp_unique hΩ (le_trans (by norm_num : (1:ℝ≥0∞) ≤ 2) hp)
      ((hex (x+y)).choose_spec)
    rw [map_add]
    exact weakPartial_Lp_add hp (hex x).choose_spec (hex y).choose_spec
  map_smul' c x := by
    apply weakPartial_Lp_unique hΩ (le_trans (by norm_num : (1:ℝ≥0∞) ≤ 2) hp)
      ((hex (c • x)).choose_spec)
    rw [map_smul]
    exact weakPartial_Lp_smul (hex x).choose_spec c

theorem weakDerivativeLpLinearMap_spec
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {Ω : Set E} (hΩ : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {p : ℝ≥0∞} (hp : 2 ≤ p) (i : Fin 2)
    (S : X →ₗ[ℝ] Lp ℝ p (volume.restrict Ω))
    (hex : ∀ x, ∃ g : Lp ℝ p (volume.restrict Ω),DeGiorgi.HasWeakPartialDeriv i g (S x) Ω)
    (x : X) : DeGiorgi.HasWeakPartialDeriv i (weakDerivativeLpLinearMap hΩ hp i S hex x) (S x) Ω :=
  (hex x).choose_spec

/-- Everywhere-defined genuine higher derivatives of a bounded linear
solution map produce a bounded derivative operator, with no assumed bound. -/
def weakDerivativeLpOperator
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set E} (hΩ : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (i : Fin 2)
    (S : X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω))
    (hex : ∀ x, ∃ g : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
      DeGiorgi.HasWeakPartialDeriv i g (S x) Ω) :
    X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω) :=
  weakDerivativeContinuousLinearMap hΩ (by linarith) i S
    (weakDerivativeLpLinearMap hΩ (by simpa using ENNReal.ofReal_le_ofReal hp) i S.toLinearMap hex)
    (weakDerivativeLpLinearMap_spec hΩ (by simpa using ENNReal.ofReal_le_ofReal hp) i S.toLinearMap hex)

theorem weakDerivativeLpOperator_spec
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {Ω : Set E} (hΩ : IsOpen Ω) [IsFiniteMeasure (volume.restrict Ω)]
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)] (i : Fin 2)
    (S : X →L[ℝ] Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω))
    (hex : ∀ x, ∃ g : Lp ℝ (ENNReal.ofReal p) (volume.restrict Ω),
      DeGiorgi.HasWeakPartialDeriv i g (S x) Ω) (x : X) :
    DeGiorgi.HasWeakPartialDeriv i (weakDerivativeLpOperator hΩ hp i S hex x) (S x) Ω :=
  (hex x).choose_spec

end RadialPower.ProjectedLinear
