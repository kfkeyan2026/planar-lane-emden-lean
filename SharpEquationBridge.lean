import SharpPotentialMultiplier
import LinearFiniteC4AllExponent

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
namespace RadialPower.ProjectedLinear
open ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original augmented equation, including every prescribed moment and
one multiplier shared by its two actual weak equations. -/
structure ContinuousPrescribedCoupledSolution {ι:Type*} [Fintype ι]
    (Ω:Set E) (a b:E→ℝ) (q:ι→E→ℝ) (f g u v:E→ℝ) (c r:ι→ℝ) : Prop where
  hu : ContinuousOn u (closure Ω)
  hv : ContinuousOn v (closure Ω)
  hPu : IsH01Poisson Ω (fun x=>a x*v x+(f x+∑i,c i*q i x)) u
  hPv : IsH01Poisson Ω (fun x=>b x*u x+(g x+∑i,c i*q i x)) v
  horth : ∀i,(∫x in Ω,q i x*(u x+v x))=r i

theorem prescribedCoupled_zero_iff {ι:Type*} [Fintype ι]
    {Ω:Set E} {a b:E→ℝ} {q:ι→E→ℝ} {f g u v:E→ℝ} {c:ι→ℝ} :
    ContinuousPrescribedCoupledSolution Ω a b q f g u v c 0 ↔
      ContinuousCoupledSolution Ω a b q f g u v c := by
  constructor
  · intro h; exact ⟨h.hu,h.hv,h.hPu,h.hPv,h.horth⟩
  · intro h; exact ⟨h.hu,h.hv,h.hPu,h.hPv,h.horth⟩

end RadialPower.ProjectedLinear
namespace RadialPower.LinearInverse.ActualLinearBackground
open NonlinearFixedPoint Residual ProjectedLinear ProjectionCell Geometric Matching MatchingGreen
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

abbrev SharpSolution (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (χ:ℝ→ℝ)
    (f g u v:E→ℝ) (c r:Fin N×Fin 2→ℝ) : Prop :=
  ContinuousPrescribedCoupledSolution Ω (d.sharpPotentialU z) (d.sharpPotentialV z)
    (d.testingWeight χ) f g u v c r

/-- Moving the genuine potential difference to the right-hand side is an
equivalence of the actual variational equations, including every moment. -/
theorem sharpSolution_iff_base (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (χ:ℝ→ℝ)
    (f g u v:E→ℝ) (c r:Fin N×Fin 2→ℝ) :
    d.SharpSolution z χ f g u v c r ↔
      ContinuousPrescribedCoupledSolution Ω d.potentialU d.potentialV (d.testingWeight χ)
        (fun x=>f x+(d.sharpPotentialU z x-d.potentialU x)*v x)
        (fun x=>g x+(d.sharpPotentialV z x-d.potentialV x)*u x) u v c r := by
  constructor
  · intro h
    refine ⟨h.hu,h.hv,?_,?_,h.horth⟩
    · exact isH01Poisson_source_congr hΩ h.hPu (fun _ _=>by ring)
    · exact isH01Poisson_source_congr hΩ h.hPv (fun _ _=>by ring)
  · intro h
    refine ⟨h.hu,h.hv,?_,?_,h.horth⟩
    · exact isH01Poisson_source_congr hΩ h.hPu (fun _ _=>by ring)
    · exact isH01Poisson_source_congr hΩ h.hPv (fun _ _=>by ring)

/-- The closed-space multiplier is exactly the original extra forcing;
there is no alternate coefficient or solution representative in this bridge. -/
theorem sharpSolution_zero_iff_closed_base
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z f u:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) (χ:ℝ→ℝ) (c:Fin N×Fin 2→ℝ) :
    d.SharpSolution z χ (closedDatumExtension f.1) (closedDatumExtension f.2)
      (closedDatumExtension u.1) (closedDatumExtension u.2) c 0 ↔
    d.Solution χ (closedDatumExtension (f+d.sharpDifferenceOperator z u).1)
      (closedDatumExtension (f+d.sharpDifferenceOperator z u).2)
      (closedDatumExtension u.1) (closedDatumExtension u.2) c := by
  have h1:EqOn
      (fun x=>d.sharpPotentialU z x*closedDatumExtension u.2 x+
        (closedDatumExtension f.1 x+∑i,c i*d.testingWeight χ i x))
      (fun x=>d.potentialU x*closedDatumExtension u.2 x+
        (closedDatumExtension (f+d.sharpDifferenceOperator z u).1 x+
          ∑i,c i*d.testingWeight χ i x)) Ω:=by
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),Prod.fst_add,
      BoundedContinuousFunction.add_apply,(d.sharpDifferenceOperator_apply z u ⟨x,subset_closure hx⟩).1]
    ring
  have h2:EqOn
      (fun x=>d.sharpPotentialV z x*closedDatumExtension u.1 x+
        (closedDatumExtension f.2 x+∑i,c i*d.testingWeight χ i x))
      (fun x=>d.potentialV x*closedDatumExtension u.1 x+
        (closedDatumExtension (f+d.sharpDifferenceOperator z u).2 x+
          ∑i,c i*d.testingWeight χ i x)) Ω:=by
    intro x hx
    simp only [closedDatumExtension_apply _ x (subset_closure hx),Prod.snd_add,
      BoundedContinuousFunction.add_apply,(d.sharpDifferenceOperator_apply z u ⟨x,subset_closure hx⟩).2]
    ring
  constructor
  · intro h
    exact ⟨h.hu,h.hv,isH01Poisson_source_congr hΩ h.hPu h1,
      isH01Poisson_source_congr hΩ h.hPv h2,h.horth⟩
  · intro h
    exact ⟨h.hu,h.hv,isH01Poisson_source_congr hΩ h.hPu h1.symm,
      isH01Poisson_source_congr hΩ h.hPv h2.symm,h.horth⟩

/-- Actual weak corrected solutions have the same zero trace, C1 closure
representative and every finite W2,t regularity, from their true continuous
sources on the original finite-C4 domain. This is not a Schauder assertion. -/
theorem sharpSolution_regularity
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) {χ:ℝ→ℝ}
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    {f g u v:E→ℝ} {c r:Fin N×Fin 2→ℝ}
    (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω))
    (hs:d.SharpSolution z χ f g u v c r) :
    DeGiorgi.MemH01 u Ω ∧ DeGiorgi.MemH01 v Ω ∧
    ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
    EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
    (∀s:ℝ,1 < s→
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal s) u Ω ∧
      DifferentialGeometry.Analysis.Sobolev.Euclidean.MemWkp 2 (ENNReal.ofReal s) v Ω) := by
  have hQ:ContinuousOn (fun x=>∑i,c i*d.testingWeight χ i x) (closure Ω):=by
    apply continuousOn_finsetSum
    intro i _
    exact ((translationTestingWeight_contDiff hχ hnear _ _ _).continuous.const_mul (c i)).continuousOn
  have hF:=((d.sharpPotentialU_continuous z).mul hs.hv).add (hf.add hQ)
  have hG:=((d.sharpPotentialV_continuous z).mul hs.hu).add (hg.add hQ)
  obtain ⟨hu1,hu0⟩:=continuous_forcing_weak_solution_C1 hΩ hb hgraph hF hs.hPu hs.hu
  obtain ⟨hv1,hv0⟩:=continuous_forcing_weak_solution_C1 hΩ hb hgraph hG hs.hPv hs.hv
  exact ⟨hs.hPu.1,hs.hPv.1,hu1,hv1,hu0,hv0,fun s hst=>
    ⟨finite_C4_continuous_poisson_global_W2_all hΩ hb hgraph hF hs.hPu hs.hu hst,
      finite_C4_continuous_poisson_global_W2_all hΩ hb hgraph hG hs.hPv hs.hv hst⟩⟩

end RadialPower.LinearInverse.ActualLinearBackground
