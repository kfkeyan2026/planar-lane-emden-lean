import TransportActualFarTailParameterJets
import TransportMatchingHarmonicCurves

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set RadialShooting
open scoped Topology ContDiff
namespace RadialPower.Matching
open Geometric ProjectionCell Transport
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Literal far tails on the same actual matching branch have genuine
parameter derivatives in their ordinary spatial C1 jets. -/
theorem uniform_matched_far_tail_C1
    {k₀ k₁ m l u E M d R : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hE : 0≤E) (hM : 0≤M) (hd : 0<d) :
    ∃ P C : ℝ,0<P ∧ 0<C ∧ ∀ p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
    ∀ hp : 1<p, ∀ hq : 1<κ*p, ∀ n : ℕ,
    ∀ z : (Fin n → Plane) → Fin n → ℝ×ℝ, ∀ ξ : Fin n → Plane,
    DifferentiableAt ℝ z ξ → ∀ j : Fin n,
    |(z ξ j).1|≤E → physicalMatchingS p κ z j ξ∈Icc l u →
    ‖fderiv ℝ (physicalMatchingL p κ z j) ξ‖+p^2*‖fderiv ℝ (physicalMatchingS p κ z j) ξ‖≤M →
    ∀ v : Fin n → Plane, ‖v‖≤1 →
    ∃ DU DV : Plane→ℝ,ContDiff ℝ 2 DU ∧ ContDiff ℝ 2 DV ∧
    ∀ x : Plane,d≤‖x-ξ j‖ → ‖x-ξ j‖≤R →
      let FU := fun t : ℝ => physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)
      let FV := fun t : ℝ => physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
        (z (ξ+t • v) j).1 ((ξ+t • v) j)
      HasDerivAt (fun t => FU t x) (DU x) 0 ∧
      HasDerivAt (fun t => FV t x) (DV x) 0 ∧
      HasDerivAt (fun t => fderiv ℝ (FU t) x) (fderiv ℝ DU x) 0 ∧
      HasDerivAt (fun t => fderiv ℝ (FV t) x) (fderiv ℝ DV x) 0 ∧
      |DU x|+‖fderiv ℝ DU x‖+|DV x|+‖fderiv ℝ DV x‖≤
        C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,C,hP,hC,hmain⟩ := uniform_actual_far_tail_parameter_jets (R:=R) hJ hk₀ hk hm hd hE
  refine ⟨P,2*C*(2*M+2),hP,by positivity,?_⟩
  intro p κ hpP hκ hp hq n z ξ hz j hell hs hvel v hv
  let L := physicalMatchingL p κ z j
  let S := physicalMatchingS p κ z j
  let path := fun t : ℝ => ξ+t • v
  obtain ⟨hL,hS,hξ,hvel'⟩ := matched_harmonic_transport_curves hp z ξ hz j hvel v hv
  have hget (b : Bool) := hmain p κ (S ξ) (z ξ j).1 hpP hκ hs hell b
    (fun t => L (path t)) (fun t => S (path t)) (fun t => (path t) j)
    (fderiv ℝ L ξ v) (fderiv ℝ S ξ v) (v j)
    (by simp [path,L,physicalMatchingL]) (by simp [path]) hL hS hξ
  obtain ⟨DU,hDU,hU⟩ := hget true
  obtain ⟨DV,hDV,hV⟩ := hget false
  refine ⟨DU,DV,hDU,hDV,?_⟩
  intro x hx hR
  have hx' : d≤‖x-path 0 j‖ := by simpa [path] using hx
  have hR' : ‖x-path 0 j‖≤R := by simpa [path] using hR
  have hu := hU x hx' hR'
  have hvv := hV x hx' hR'
  dsimp only at hu hvv ⊢
  have hfunU (t : ℝ) : physicalRemainderU (matchedProfile p κ (z (path t) j).2 hp hq)
      (z (path t) j).1 ((path t) j) =
      (fun y => selectedTailAmplitude true p κ (L (path t))*
        selectedOriginalTail true (p,(κ,S (path t))) (Real.exp (L (path t))*‖y-path t j‖)) := by
    funext y
    exact (matched_physical_tail_eq p κ (z (path t) j).2 (z (path t) j).1 hp hq ((path t) j) y).1
  have hfunV (t : ℝ) : physicalRemainderV (matchedProfile p κ (z (path t) j).2 hp hq)
      (z (path t) j).1 ((path t) j) =
      (fun y => selectedTailAmplitude false p κ (L (path t))*
        selectedOriginalTail false (p,(κ,S (path t))) (Real.exp (L (path t))*‖y-path t j‖)) := by
    funext y
    exact (matched_physical_tail_eq p κ (z (path t) j).2 (z (path t) j).1 hp hq ((path t) j) y).2
  have hdu : HasDerivAt (fun t => physicalRemainderU (matchedProfile p κ (z (path t) j).2 hp hq)
      (z (path t) j).1 (path t j) x) (DU x) 0 := by simpa only [hfunU] using hu.1
  have hdv : HasDerivAt (fun t => physicalRemainderV (matchedProfile p κ (z (path t) j).2 hp hq)
      (z (path t) j).1 (path t j) x) (DV x) 0 := by simpa only [hfunV] using hvv.1
  have hgu : HasDerivAt (fun t => fderiv ℝ (physicalRemainderU (matchedProfile p κ (z (path t) j).2 hp hq)
      (z (path t) j).1 (path t j)) x) (fderiv ℝ DU x) 0 := by simpa only [hfunU] using hu.2.1
  have hgv : HasDerivAt (fun t => fderiv ℝ (physicalRemainderV (matchedProfile p κ (z (path t) j).2 hp hq)
      (z (path t) j).1 (path t j)) x) (fderiv ℝ DV x) 0 := by simpa only [hfunV] using hvv.2.1
  refine ⟨hdu,hdv,hgu,hgv,?_⟩
  have hh := add_le_add hu.2.2 hvv.2.2
  have hvsmall : |fderiv ℝ L ξ v|+‖v j‖+|fderiv ℝ S ξ v|≤2*M+2 := by
    dsimp only [L,S] at *
    linarith
  have he : 0≤(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by positivity
  have hbnd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvsmall (show 0≤2*C by positivity)) he
  ring_nf at hh hbnd ⊢
  linarith only [hh,hbnd]

end RadialPower.Matching
