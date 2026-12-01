import LinearContinuousCoupledFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set MeasureTheory
open scoped BoundedContinuousFunction BigOperators
namespace RadialPower.ProjectedLinear
open ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The exact weak Dirichlet graph, including equality only on the actual
open domain, as supplied by the constructed compact Dirichlet operator. -/
def ClosedDirichletGraph {Ω : Set E}
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) : Prop :=
  ∀ (f : closure Ω →ᵇ ℝ) (g u : E → ℝ),
    (∀ x (hx : x∈Ω), g x=f ⟨x,subset_closure hx⟩) →
    ContinuousOn u (closure Ω) →
    ((∀ x : closure Ω,u x=G f x) ↔ IsH01Poisson Ω g u)

theorem closed_fixed_point_is_coupled_solution {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ι : Type*} [Fintype ι]
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (A B : closure Ω →ᵇ ℝ) (Q : ι → closure Ω →ᵇ ℝ)
    (a b : E → ℝ) (q : ι → E → ℝ)
    (hA : ∀ x : closure Ω,A x=a x) (hB : ∀ x : closure Ω,B x=b x)
    (hQ : ∀ j (x : closure Ω),Q j x=q j x)
    (f g u v : closure Ω →ᵇ ℝ) (c : ι → ℝ)
    (hu : u=G (A*v+finiteClosedSource Q c)+G f)
    (hv : v=G (B*u+finiteClosedSource Q c)+G g)
    (ho : finiteClosedOrthogonality hΩ hb Q (u,v)=0) :
    ContinuousCoupledSolution Ω a b q (closedDatumExtension f) (closedDatumExtension g)
      (closedDatumExtension u) (closedDatumExtension v) c := by
  have huC := (closedDatumExtension u).continuous.continuousOn (s:=closure Ω)
  have hvC := (closedDatumExtension v).continuous.continuousOn (s:=closure Ω)
  have hbridge (A' : closure Ω →ᵇ ℝ) (a' : E → ℝ)
      (hA' : ∀ x : closure Ω,A' x=a' x)
      (F U V : closure Ω →ᵇ ℝ)
      (he : U=G (A'*V+finiteClosedSource Q c)+G F) :
      IsH01Poisson Ω
        (fun x=>a' x*closedDatumExtension V x+
          (closedDatumExtension F x+∑ j,c j*q j x)) (closedDatumExtension U) := by
    apply (hG (A'*V+(F+finiteClosedSource Q c)) _ _ ?_
      (closedDatumExtension U).continuous.continuousOn).mp
    · intro x
      rw [closedDatumExtension_apply U x x.property,he,←map_add]
      congr 2
      abel
    · intro x hx
      simp only [closedDatumExtension_apply _ x (subset_closure hx),
        BoundedContinuousFunction.add_apply,BoundedContinuousFunction.mul_apply,
        finiteClosedSource_apply,BoundedContinuousFunction.sum_apply,
        BoundedContinuousFunction.smul_apply,smul_eq_mul,hA',hQ]
  refine ⟨huC,hvC,hbridge A a hA f u v hu,hbridge B b hB g v u hv,?_⟩
  intro j
  have hj := congrFun ho j
  rw [finiteClosedOrthogonality_apply] at hj
  change (∫ x in Ω,closedDatumExtension (Q j) x*
    (closedDatumExtension u x+closedDatumExtension v x))=0 at hj
  rw [←hj]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict hΩ.measurableSet] with x hx
  rw [closedDatumExtension_apply (Q j) x (subset_closure hx),hQ]

theorem closed_algebraic_kernel_zero_of_weak_kernel {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {ι : Type*} [Fintype ι]
    (G : (closure Ω →ᵇ ℝ) →L[ℝ] (closure Ω →ᵇ ℝ)) (hG : ClosedDirichletGraph G)
    (A B : closure Ω →ᵇ ℝ) (Q : ι → closure Ω →ᵇ ℝ)
    (a b : E → ℝ) (q : ι → E → ℝ)
    (hA : ∀ x : closure Ω,A x=a x) (hB : ∀ x : closure Ω,B x=b x)
    (hQ : ∀ j (x : closure Ω),Q j x=q j x)
    (hker : ∀ u v c,ContinuousCoupledSolution Ω a b q (fun _=>0) (fun _=>0) u v c →
      EqOn u (fun _=>0) (closure Ω) ∧ EqOn v (fun _=>0) (closure Ω) ∧ c=0) :
    ∀ u v c,u=G (A*v+finiteClosedSource Q c) → v=G (B*u+finiteClosedSource Q c) →
      finiteClosedOrthogonality hΩ hb Q (u,v)=0 → u=0 ∧ v=0 ∧ c=0 := by
  intro u v c hu hv ho
  have hs := closed_fixed_point_is_coupled_solution hΩ hb G hG A B Q a b q hA hB hQ
    0 0 u v c (by simpa using hu) (by simpa using hv) ho
  have hs0 : ContinuousCoupledSolution Ω a b q (fun _=>0) (fun _=>0)
      (closedDatumExtension u) (closedDatumExtension v) c := by
    refine ⟨hs.hu,hs.hv,?_,?_,hs.horth⟩
    · exact isH01Poisson_source_congr hΩ hs.hPu (by
        intro x hx
        simp only [closedDatumExtension_apply _ x (subset_closure hx)]
        rfl)
    · exact isH01Poisson_source_congr hΩ hs.hPv (by
        intro x hx
        simp only [closedDatumExtension_apply _ x (subset_closure hx)]
        rfl)
  obtain ⟨hu0,hv0,hc0⟩ := hker _ _ c hs0
  refine ⟨?_,?_,hc0⟩
  · ext x
    change u x=0
    simpa only [closedDatumExtension_apply u x x.property] using hu0 x.property
  · ext x
    change v x=0
    simpa only [closedDatumExtension_apply v x x.property] using hv0 x.property

end RadialPower.ProjectedLinear
