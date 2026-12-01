import ReducedMatchedHarmonicMovingJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperReducedQuantitativeHarmonicMovingJet
import TransportMatchingHarmonicCurves

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter InnerProductSpace RadialShooting
open scoped Topology
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.Matching
namespace PlanarArxiv.Construction
open Geometric ProjectionCell Transport ReducedEquations ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The same classical harmonic remainders on a differentiable matching
branch have genuine moving derivatives. Only their literal boundary traces
are supplied; the harmonic derivatives and bounds are conclusions. -/
theorem uniform_matched_harmonic_moving_jet_bound
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u E M B d r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hE : 0≤E) (hM : 0≤M) (hB : 0≤B) (hd : 0<d) (hr : 0<r) :
    ∃ P C : ℝ, 0<P ∧ 0<C ∧ ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
    ∀ hp : 1<p, ∀ hq : 1<κ*p, ∀ n : ℕ,
    ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ : Fin n → Plane,
    DifferentiableAt ℝ z ξ → ∀ j : Fin n,
    |(z ξ j).1|≤E → physicalMatchingS p κ z j ξ∈Icc l u →
    ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤M →
    ∀ v : Fin n → Plane, ‖v‖≤1 → Metric.ball (ξ j) d⊆Ω →
    ∀ RU RV : ℝ → Plane → ℝ,
    (∀ᶠ t in 𝓝 (0:ℝ),
      ContinuousOn (RU t) (closure Ω) ∧ ContinuousOn (RV t) (closure Ω) ∧
      HarmonicOnNhd (RU t) Ω ∧ HarmonicOnNhd (RV t) Ω ∧
      EqOn (RU t) (physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω) ∧
      EqOn (RV t) (physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)) (frontier Ω)) →
    ∀ x:Plane, Metric.ball x r⊆Ω → ∀ W : Plane, ‖W‖≤B →
      let ru := fun t : ℝ => RU t (x+t • W)
      let rv := fun t : ℝ => RV t (x+t • W)
      let gu := fun t : ℝ => fderiv ℝ (RU t) (x+t • W)
      let gv := fun t : ℝ => fderiv ℝ (RV t) (x+t • W)
      HasDerivAt ru (deriv ru 0) 0 ∧ HasDerivAt rv (deriv rv 0) 0 ∧
      HasDerivAt gu (deriv gu 0) 0 ∧ HasDerivAt gv (deriv gv 0) 0 ∧
        |ru 0|+‖gu 0‖+|deriv ru 0|+‖deriv gu 0‖+
          |rv 0|+‖gv 0‖+|deriv rv 0|+‖deriv gv 0‖ ≤ C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,C,hP,hC,hmain⟩ := uniform_actual_harmonic_moving_jet_bound hΩ hb hgraph hJ hk₀ hk hm hd hE hr
  refine ⟨P,2*C*(2*M+B+2),hP,by positivity,?_⟩
  intro p κ hpP hκ hp hq n z ξ hz j hell hs hvel v hv hball RU RV hR x hxball W hW
  let L := physicalMatchingL p κ z j
  let S := physicalMatchingS p κ z j
  let path := fun t : ℝ => ξ+t • v
  obtain ⟨hL,hS,hξ,hvel'⟩ := matched_harmonic_transport_curves hp z ξ hz j hvel v hv
  have hX : HasDerivAt (fun t : ℝ => x+t • W) W 0 := by
    simpa only [zero_smul,add_zero,one_smul,id_eq] using ((hasDerivAt_id (0:ℝ)).smul_const W).const_add x
  have htrace (b : Bool) :
      ∀ᶠ t in 𝓝 (0:ℝ),
      ContinuousOn ((if b then RU else RV) t) (closure Ω) ∧
      HarmonicOnNhd ((if b then RU else RV) t) Ω ∧
      EqOn ((if b then RU else RV) t)
        (fun y => selectedTailAmplitude b p κ (L (path t))*
          selectedOriginalTail b (p,(κ,S (path t))) (Real.exp (L (path t))*‖y-(path t) j‖))
        (frontier Ω) := by
    filter_upwards [hR] with t ht
    cases b
    · refine ⟨ht.2.1,ht.2.2.2.1,?_⟩
      intro y hy
      exact (ht.2.2.2.2.2 hy).trans
        (matched_physical_tail_eq p κ (z (path t) j).2 (z (path t) j).1 hp hq ((path t) j) y).2
    · refine ⟨ht.1,ht.2.2.1,?_⟩
      intro y hy
      exact (ht.2.2.2.2.1 hy).trans
        (matched_physical_tail_eq p κ (z (path t) j).2 (z (path t) j).1 hp hq ((path t) j) y).1
  have hget (b : Bool) :
      let H := if b then RU else RV
      let r := fun t : ℝ => H t (x+t • W)
      let g := fun t : ℝ => fderiv ℝ (H t) (x+t • W)
      HasDerivAt r (deriv r 0) 0 ∧ HasDerivAt g (deriv g 0) 0 ∧
        |r 0|+‖g 0‖+|deriv r 0|+‖deriv g 0‖≤C*(2*M+B+2)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
    have hh := hmain p κ (S ξ) (z ξ j).1 hpP hκ hs hell b
      (fun t => L (path t)) (fun t => S (path t)) (fun t => (path t) j)
      (fderiv ℝ L ξ v) (fderiv ℝ S ξ v) (v j)
      (by simp [path,L,physicalMatchingL]) (by simp [path])
      hL hS hξ (by simpa [path] using hball) (if b then RU else RV) (htrace b)
    have hmoving := hh (fun t : ℝ => x+t • W) W hX (by simpa using hxball)
    dsimp only at hmoving ⊢
    refine ⟨hmoving.1,hmoving.2.1,hmoving.2.2.trans ?_⟩
    have hcoef : 1+|fderiv ℝ L ξ v|+‖v j‖+|fderiv ℝ S ξ v|+‖W‖≤2*M+B+2 := by
      dsimp only [L,S] at *
      linarith
    have he : 0≤(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by positivity
    convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoef hC.le) he using 1 <;> ring
  have hu := hget true
  have hvv := hget false
  simp only [Bool.false_eq_true,if_false,if_true] at hu hvv
  refine ⟨hu.1,hvv.1,hu.2.1,hvv.2.1,?_⟩
  dsimp only at hu hvv ⊢
  have hh := add_le_add hu.2.2 hvv.2.2
  have heq : C*(2*M+B+2)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p+
      C*(2*M+B+2)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p =
      2*C*(2*M+B+2)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by ring
  rw [heq] at hh
  linarith only [hh]

end PlanarArxiv.Construction
