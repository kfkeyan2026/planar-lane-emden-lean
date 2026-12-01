import LinearClosedDirichletGraphBridge
import SharpEquationBridge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction BigOperators

namespace RadialPower.TransportCorrection
open ProjectedLinear ProjectionWeak
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The original prescribed-moment PDE gives the fixed-domain Dirichlet
equations, including its nonzero moment vector. -/
theorem prescribed_solution_fixed_dirichlet {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {ι : Type*} [Fintype ι]
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (A B : closure Ω →ᵇ ℝ) (Q : ι → closure Ω →ᵇ ℝ)
    (a b : Plane → ℝ) (q : ι → Plane → ℝ)
    (hA : ∀ x : closure Ω, A x=a x) (hB : ∀ x : closure Ω, B x=b x)
    (hQ : ∀ i (x : closure Ω), Q i x=q i x)
    (f g u v : closure Ω →ᵇ ℝ) (c r : ι → ℝ)
    (hs : ContinuousPrescribedCoupledSolution Ω a b q
      (closedDatumExtension f) (closedDatumExtension g)
      (closedDatumExtension u) (closedDatumExtension v) c r) :
    u=G (A*v+f+finiteClosedSource Q c) ∧
    v=G (B*u+g+finiteClosedSource Q c) ∧
    finiteClosedOrthogonality hΩ hb Q (u,v)=r := by
  have hbridge (A' : closure Ω →ᵇ ℝ) (a' : Plane → ℝ)
      (hA' : ∀ x : closure Ω, A' x=a' x) (F U V : closure Ω →ᵇ ℝ)
      (hs' : IsH01Poisson Ω
        (fun x => a' x*closedDatumExtension V x+
          (closedDatumExtension F x+∑ i,c i*q i x)) (closedDatumExtension U)) :
      U=G (A'*V+F+finiteClosedSource Q c) := by
    have hsrc : ∀ x (hx : x∈Ω),
        a' x*closedDatumExtension V x+(closedDatumExtension F x+∑ i,c i*q i x)=
          (A'*V+F+finiteClosedSource Q c) ⟨x,subset_closure hx⟩ := by
      intro x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx),
        BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
        finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,
        BoundedContinuousFunction.smul_apply,smul_eq_mul,hA',hQ]
      ring
    have he := (hG _ _ _ hsrc (closedDatumExtension U).continuous.continuousOn).mpr hs'
    ext x
    simpa only [closedDatumExtension_apply U x x.property] using he x
  refine ⟨hbridge A a hA f u v hs.hPu,hbridge B b hB g v u hs.hPv,?_⟩
  funext i
  rw [finiteClosedOrthogonality_apply]
  calc
    _ = ∫ x in Ω,q i x*(closedDatumExtension u x+closedDatumExtension v x) := by
      apply integral_congr_ae
      filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
      rw [closedDatumExtension_apply (Q i) x (subset_closure hx),hQ]
    _ = r i := hs.horth i

end RadialPower.TransportCorrection
