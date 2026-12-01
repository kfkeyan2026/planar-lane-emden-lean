import PaperTransportHarmonicOperatorQuantitative
import TransportMatchingHarmonicCurves

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter InnerProductSpace RadialShooting
open scoped Topology
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric ProjectionCell Transport ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The same classical harmonic remainders on a differentiable matching
branch have genuine moving derivatives. Only their literal boundary traces
are supplied; the harmonic derivatives and bounds are conclusions. -/
theorem uniform_matched_harmonic_operator_C1
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u E M d : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hE : 0≤E) (hM : 0≤M) (hd : 0<d) :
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
    ∃ DU DV : Plane → ℝ, ContDiffOn ℝ 1 DU (closure Ω) ∧
      ContDiffOn ℝ 1 DV (closure Ω) ∧ (∀ x∈closure Ω,
      HasDerivAt (fun t => RU t x) (DU x) 0 ∧
      HasDerivAt (fun t => RV t x) (DV x) 0 ∧
      HasDerivAt (fun t => fderivWithin ℝ (RU t) (closure Ω) x)
        (fderivWithin ℝ DU (closure Ω) x) 0 ∧
      HasDerivAt (fun t => fderivWithin ℝ (RV t) (closure Ω) x)
        (fderivWithin ℝ DV (closure Ω) x) 0 ∧
      (|DU x|+‖fderivWithin ℝ DU (closure Ω) x‖+
        |DV x|+‖fderivWithin ℝ DV (closure Ω) x‖ ≤
        C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
      (|RU 0 x|+‖fderivWithin ℝ (RU 0) (closure Ω) x‖+
        |RV 0 x|+‖fderivWithin ℝ (RV 0) (closure Ω) x‖ ≤
        C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p)) ∧
      ∀ (X : ℝ→Plane) (w : Plane), HasDerivAt X w 0 → X 0∈Ω →
        HasDerivAt (fun t => RU t (X t))
          (deriv (fun t => RU t (X 0)) 0+fderiv ℝ (RU 0) (X 0) w) 0 ∧
        HasDerivAt (fun t => RV t (X t))
          (deriv (fun t => RV t (X 0)) 0+fderiv ℝ (RV 0) (X 0) w) 0 := by
  obtain ⟨P,C,hP,hC,hmain⟩ := uniform_actual_harmonic_operator_C1 hΩ hb hgraph hJ hk₀ hk hm hd hE
  refine ⟨P,2*C*(2*M+2),hP,by positivity,?_⟩
  intro p κ hpP hκ hp hq n z ξ hz j hell hs hvel v hv hball RU RV hR
  let L := physicalMatchingL p κ z j
  let S := physicalMatchingS p κ z j
  let path := fun t : ℝ => ξ+t • v
  obtain ⟨hL,hS,hξ,hvel'⟩ := matched_harmonic_transport_curves hp z ξ hz j hvel v hv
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
  have hget (b : Bool) := hmain p κ (S ξ) (z ξ j).1 hpP hκ hs hell b
    (fun t => L (path t)) (fun t => S (path t)) (fun t => (path t) j)
    (fderiv ℝ L ξ v) (fderiv ℝ S ξ v) (v j)
    (by simp [path,L,physicalMatchingL]) (by simp [path])
    hL hS hξ (by simpa [path] using hball) (if b then RU else RV) (htrace b)
  obtain ⟨DU,hDUreg,hU,hDU,hBU,_hMU,hOU⟩ := hget true
  obtain ⟨DV,hDVreg,hV,hDV,hBV,_hMV,hOV⟩ := hget false
  simp only [Bool.false_eq_true,if_false,if_true] at hU hDU hBU hV hDV hBV hOU hOV
  refine ⟨DU,DV,hDUreg,hDVreg,?_,?_⟩
  · intro x hx
    refine ⟨(hU x hx).1,(hV x hx).1,(hU x hx).2,(hV x hx).2,?_,?_⟩
    · have hh := add_le_add (hDU x hx) (hDV x hx)
      have hvsmall : |fderiv ℝ L ξ v|+‖v j‖+|fderiv ℝ S ξ v|≤2*M+2 := by
        dsimp only [L,S] at *
        linarith
      have he : 0≤(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by positivity
      have hbnd := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hvsmall (show 0≤2*C by positivity)) he
      ring_nf at hh hbnd ⊢
      linarith only [hh,hbnd]
    · have hh := add_le_add (hBU x hx) (hBV x hx)
      have he : 0≤(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by positivity
      have hfac : 1≤2*M+2 := by linarith
      have hbnd := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfac (show 0≤2*C by positivity)) he
      ring_nf at hh hbnd ⊢
      linarith only [hh,hbnd]
  · intro X w hX hx
    exact ⟨hOU X w hX hx,hOV X w hX hx⟩

end PlanarArxiv.Construction
