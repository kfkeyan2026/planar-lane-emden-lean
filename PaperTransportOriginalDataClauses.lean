import PaperTransportFullResidualTransport
import PaperTransportActualTesting
import PaperTransportCanonicalHarmonicJets

set_option autoImplicit false
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction.TransportData
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell Residual ProjectedLinear
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {Ω : Set Plane}
  (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
  (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
  (p κ : ℝ) (hp : 1<p) (hq : 1<κ*p)
  (z : (Fin n→Plane)→Fin n→ℝ×ℝ)
  (RU RV : (Fin n→Plane)→Fin n→Plane→ℝ)
  (ζ : ℝ→ℝ) (ξ v : Fin n→Plane)

/-- The literal projected sum on the original configuration transport. -/
def projectionU (x : Plane) (t : ℝ) : ℝ :=
  ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v))
    (RU (ξ+t • v)) j (x+t • configurationTransportVelocity ζ ξ v x)

def projectionV (x : Plane) (t : ℝ) : ℝ :=
  ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v))
    (RV (ξ+t • v)) j (x+t • configurationTransportVelocity ζ ξ v x)

/-- The original Laplacian residual, not a substitute source expression. -/
def residualU (x : Plane) (t : ℝ) : ℝ :=
  projectedResidualU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v))
    (RU (ξ+t • v)) (RV (ξ+t • v)) (x+t • configurationTransportVelocity ζ ξ v x)

def residualV (x : Plane) (t : ℝ) : ℝ :=
  projectedResidualV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v))
    (RU (ξ+t • v)) (RV (ξ+t • v)) (x+t • configurationTransportVelocity ζ ξ v x)

/-- The four quantitative clauses of Lemma 4.2 and the actual closed-domain
harmonic parameter jets, all for one fixed original projection family. -/
structure Estimates (χ : ℝ→ℝ) (m σ η C : ℝ) : Prop where
  matching : ∀j, ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+
    p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤C
  projection_hasDeriv : ∀x∈Ω,
    HasDerivAt (projectionU hΩ hb hgraph p κ hp hq z RU ζ ξ v x)
      (deriv (projectionU hΩ hb hgraph p κ hp hq z RU ζ ξ v x) 0) 0 ∧
    HasDerivAt (projectionV hΩ hb hgraph p κ hp hq z RV ζ ξ v x)
      (deriv (projectionV hΩ hb hgraph p κ hp hq z RV ζ ξ v x) 0) 0
  projection_bound :
    let du:=fun x=>deriv (projectionU hΩ hb hgraph p κ hp hq z RU ζ ξ v x) 0
    let dv:=fun x=>deriv (projectionV hΩ hb hgraph p κ hp hq z RV ζ ξ v x) 0
    BddAbove ((fun x=>|du x|) '' Ω) ∧ BddAbove ((fun x=>|dv x|) '' Ω) ∧
      starGauge Ω (fun _=>1) du+starGauge Ω (fun _=>1) dv≤C/p
  residual_hasDeriv : ∀x∈Ω,
    HasDerivAt (residualU hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x)
      (deriv (residualU hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x) 0) 0 ∧
    HasDerivAt (residualV hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x)
      (deriv (residualV hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x) 0) 0
  residual_bound :
    let w:=residualWeight σ (fun j=>Real.exp (-physicalMatchingL p κ z j ξ)) ξ
    let du:=fun x=>deriv (residualU hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x) 0
    let dv:=fun x=>deriv (residualV hΩ hb hgraph p κ hp hq z RU RV ζ ξ v x) 0
    BddAbove ((fun x=>|du x|/w x) '' Ω) ∧ BddAbove ((fun x=>|dv x|/w x) '' Ω) ∧
      starGauge Ω w du+starGauge Ω w dv≤C*(Real.exp (-(p*concentrationRate κ)))^η/p
  testing : ∀i : Fin n,∀j : Fin 2,
    ∃Qdot : Plane→ℝ,Continuous Qdot ∧ Integrable Qdot ∧
      (∀x,HasDerivAt (fun t : ℝ=>translationTestingWeight χ
        (Real.exp (-physicalMatchingL p κ z i (ξ+t • v))) ((ξ+t • v) i) j
        (x+t • configurationTransportVelocity ζ ξ v x)) (Qdot x) 0) ∧
      starGauge Ω (residualWeight σ (fun k=>Real.exp (-physicalMatchingL p κ z k ξ)) ξ) Qdot+
        (∫x in Ω,|Qdot x|)≤C
  harmonic_jets : ∀i : Fin n,∃DU DV : Plane→ℝ,
    ContDiffOn ℝ 1 DU (closure Ω) ∧ ContDiffOn ℝ 1 DV (closure Ω) ∧ ∀x∈closure Ω,
    HasDerivAt (fun t : ℝ=>RU (ξ+t • v) i x) (DU x) 0 ∧
    HasDerivAt (fun t : ℝ=>RV (ξ+t • v) i x) (DV x) 0 ∧
    HasDerivAt (fun t : ℝ=>fderivWithin ℝ (RU (ξ+t • v) i) (closure Ω) x)
      (fderivWithin ℝ DU (closure Ω) x) 0 ∧
    HasDerivAt (fun t : ℝ=>fderivWithin ℝ (RV (ξ+t • v) i) (closure Ω) x)
      (fderivWithin ℝ DV (closure Ω) x) 0 ∧
    (|DU x|+‖fderivWithin ℝ DU (closure Ω) x‖+|DV x|+‖fderivWithin ℝ DV (closure Ω) x‖≤
      C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
    (|RU ξ i x|+‖fderivWithin ℝ (RU ξ i) (closure Ω) x‖+
      |RV ξ i x|+‖fderivWithin ℝ (RV ξ i) (closure Ω) x‖≤
      C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p)

theorem Estimates.mono {χ : ℝ→ℝ} {m σ η C D : ℝ}
    (h : Estimates hΩ hb hgraph p κ hp hq z RU RV ζ ξ v χ m σ η C)
    (hCD : C≤D) : Estimates hΩ hb hgraph p κ hp hq z RU RV ζ ξ v χ m σ η D := by
  have hp0 : 0<p:=zero_lt_one.trans hp
  refine ⟨fun j=>(h.matching j).trans hCD,h.projection_hasDeriv,?_,h.residual_hasDeriv,?_,?_,?_⟩
  · exact ⟨h.projection_bound.1,h.projection_bound.2.1,
      h.projection_bound.2.2.trans (div_le_div_of_nonneg_right hCD hp0.le)⟩
  · exact ⟨h.residual_bound.1,h.residual_bound.2.1,h.residual_bound.2.2.trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (by positivity)) hp0.le)⟩
  · intro i j
    obtain ⟨Q,hc,hi,hd,hbnd⟩:=h.testing i j
    exact ⟨Q,hc,hi,hd,hbnd.trans hCD⟩
  · intro i
    obtain ⟨DU,DV,hDU,hDV,hh⟩:=h.harmonic_jets i
    refine ⟨DU,DV,hDU,hDV,?_⟩
    intro x hx
    have ht:=hh x hx
    have hbnd : C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p≤
        D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (by positivity)) hp0.le
    exact ⟨ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,ht.2.2.2.2.1.trans hbnd,ht.2.2.2.2.2.trans hbnd⟩

end PlanarArxiv.Construction.TransportData
