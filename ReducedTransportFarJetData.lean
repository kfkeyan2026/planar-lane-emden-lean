import ReducedTransportFarSpatialJets
import TransportOriginalCurveData
import ProjectionParameterShift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open Matching MatchingGreen ProjectionCell Geometric Residual
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Conversion of second base jets and first parameter jets to the four
quantities occurring under a constant spatial transport. -/
theorem transported_first_jet_pair_bound
    (F G D Q:E→ℝ) (x W:E) {A B:ℝ}
    (hW:‖W‖≤1)
    (h1:‖fderiv ℝ F x‖+‖fderiv ℝ G x‖≤A)
    (h2:‖fderiv ℝ (fderiv ℝ F) x‖+‖fderiv ℝ (fderiv ℝ G) x‖≤A)
    (hD:|D x|+‖fderiv ℝ D x‖+|Q x|+‖fderiv ℝ Q x‖≤B) :
    |D x+fderiv ℝ F x W|+‖fderiv ℝ D x+fderiv ℝ (fderiv ℝ F) x W‖+
      |Q x+fderiv ℝ G x W|+‖fderiv ℝ Q x+fderiv ℝ (fderiv ℝ G) x W‖≤B+2*A := by
  have hvF : |fderiv ℝ F x W|≤‖fderiv ℝ F x‖ :=
    ((fderiv ℝ F x).le_opNorm W).trans (mul_le_of_le_one_right (norm_nonneg _) hW)
  have hvG : |fderiv ℝ G x W|≤‖fderiv ℝ G x‖ :=
    ((fderiv ℝ G x).le_opNorm W).trans (mul_le_of_le_one_right (norm_nonneg _) hW)
  have hgF : ‖fderiv ℝ (fderiv ℝ F) x W‖≤‖fderiv ℝ (fderiv ℝ F) x‖ :=
    ((fderiv ℝ (fderiv ℝ F) x).le_opNorm W).trans (mul_le_of_le_one_right (norm_nonneg _) hW)
  have hgG : ‖fderiv ℝ (fderiv ℝ G) x W‖≤‖fderiv ℝ (fderiv ℝ G) x‖ :=
    ((fderiv ℝ (fderiv ℝ G) x).le_opNorm W).trans (mul_le_of_le_one_right (norm_nonneg _) hW)
  linarith [abs_add_le (D x) (fderiv ℝ F x W),abs_add_le (Q x) (fderiv ℝ G x W),
    norm_add_le (fderiv ℝ D x) (fderiv ℝ (fderiv ℝ F) x W),
    norm_add_le (fderiv ℝ Q x) (fderiv ℝ (fderiv ℝ G) x W)]

/-- The already proved original transport data give genuine fixed-point
parameter jets and all base spatial jets needed on the moving circles.
The moving derivative candidates are quantitatively small as a consequence. -/
theorem uniform_actual_far_transport_jet_data {n:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u d R M r Cd:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2 < m) (hd:0<d) (hM:0≤M) (hr:0<r) (hCd:0≤Cd) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ:ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀hp:1<p,∀hq:1<κ*p,∀z:(Fin n→E)→Fin n→ℝ×ℝ,
      ∀RU RV:(Fin n→E)→Fin n→E→ℝ,∀ξ v:Fin n→E,∀χ ζ:ℝ→ℝ,∀σ η:ℝ,
      (∀j,|(z ξ j).1|≤M ∧ |(z ξ j).2|≤M) →
      ActualHarmonicTailSpec Ω p κ hp hq ξ (z ξ) (RU ξ) (RV ξ) →
      TransportData.Estimates hΩ hb hgraph p κ hp hq z RU RV ζ ξ v χ m σ η Cd →
      TransportData.FarEstimates Ω p κ hp hq z RU RV ξ v m d Cd →
      ∀j:Fin n,∃DU DV:E→ℝ,ContDiffOn ℝ 1 DU (closure Ω) ∧ ContDiffOn ℝ 1 DV (closure Ω) ∧
        ∀x∈Ω,ball x r⊆Ω → d≤‖x-ξ j‖ → ‖x-ξ j‖≤R →
        let FU:=fun (t:ℝ) y=>physicalRemainderU (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
          (z (ξ+t • v) j).1 ((ξ+t • v) j) y-RU (ξ+t • v) j y
        let FV:=fun (t:ℝ) y=>physicalRemainderV (matchedProfile p κ (z (ξ+t • v) j).2 hp hq)
          (z (ξ+t • v) j).1 ((ξ+t • v) j) y-RV (ξ+t • v) j y
        ContDiffAt ℝ 2 (FU 0) x ∧ ContDiffAt ℝ 2 (FV 0) x ∧
        HasDerivAt (fun t=>FU t x) (DU x) 0 ∧ HasDerivAt (fun t=>FV t x) (DV x) 0 ∧
        HasDerivAt (fun t=>fderiv ℝ (FU t) x) (fderiv ℝ DU x) 0 ∧
        HasDerivAt (fun t=>fderiv ℝ (FV t) x) (fderiv ℝ DV x) 0 ∧
        (∀j:ℕ,j≤2 → ‖iteratedFDeriv ℝ j (FU 0) x‖+‖iteratedFDeriv ℝ j (FV 0) x‖≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
        ∀W:E,‖W‖≤1 →
          |DU x+fderiv ℝ (FU 0) x W|+‖fderiv ℝ DU x+fderiv ℝ (fderiv ℝ (FU 0)) x W‖+
          |DV x+fderiv ℝ (FV 0) x W|+‖fderiv ℝ DV x+fderiv ℝ (fderiv ℝ (FV 0)) x W‖≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P₀,A,hP₀,hA,hbase⟩ := uniform_actual_far_remainder_two_jets (R:=R) hJ hk₀ hk hm hd hM hr
  obtain ⟨PS,_hPS,hshift⟩ := hJ.uniform_shift hk₀ hk hM
  let C:=1+Cd+3*A*(1+Cd)
  have hAC : A*(1+Cd)≤C := by dsimp [C]; nlinarith
  refine ⟨max P₀ PS,C,hP₀.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ hpP hκ hp hq z RU RV ξ v χ ζ σ η hz hspec hData hFar j
  obtain ⟨DU,DV,hDU,hDV,hder⟩ := hFar.jets j
  obtain ⟨_HU,_HV,_hHU,_hHV,hH⟩ := hData.harmonic_jets j
  have hvalue : ∀y∈Ω,|RU ξ j y|+|RV ξ j y|≤Cd*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
    intro y hy
    have hh := (hH y (subset_closure hy)).2.2.2.2.2
    linarith [norm_nonneg (fderivWithin ℝ (RU ξ j) (closure Ω) y),
      norm_nonneg (fderivWithin ℝ (RV ξ j) (closure Ω) y)]
  have hs := hshift p κ (z ξ j).2 ((le_max_right _ _).trans hpP) hκ (hz j).2
  have hbnd := hbase p κ _ (z ξ j).1 ((le_max_left _ _).trans hpP) hκ hs (hz j).1
    (matchedProfile p κ (z ξ j).2 hp hq) (ξ j) Ω (RU ξ j) (RV ξ j) Cd hCd
    (hspec j).2.2.1 (hspec j).2.2.2.1 hvalue
  refine ⟨DU,DV,hDU,hDV,?_⟩
  intro x hx hxball hdx hxR FU FV
  have h0 := hbnd x hxball hdx hxR
  have ht := hder x hx hdx
  have hFU : FU 0 = (fun y=>physicalRemainderU (matchedProfile p κ (z ξ j).2 hp hq)
      (z ξ j).1 (ξ j) y-RU ξ j y) := by
    change (fun q:Fin n→E => fun y=>physicalRemainderU (matchedProfile p κ (z q j).2 hp hq)
      (z q j).1 (q j) y-RU q j y) (ξ+0 • v) = _
    rw [zero_smul,add_zero]
  have hFV : FV 0 = (fun y=>physicalRemainderV (matchedProfile p κ (z ξ j).2 hp hq)
      (z ξ j).1 (ξ j) y-RV ξ j y) := by
    change (fun q:Fin n→E => fun y=>physicalRemainderV (matchedProfile p κ (z q j).2 hp hq)
      (z q j).1 (q j) y-RV q j y) (ξ+0 • v) = _
    rw [zero_smul,add_zero]
  have hu : ContDiffAt ℝ 2 (FU 0) x := by
    rw [hFU]
    exact h0.1
  have hv : ContDiffAt ℝ 2 (FV 0) x := by
    rw [hFV]
    exact h0.2.1
  have hjets (j:ℕ) (hj:j≤2) : ‖iteratedFDeriv ℝ j (FU 0) x‖+‖iteratedFDeriv ℝ j (FV 0) x‖≤
      A*(1+Cd)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
    rw [hFU,hFV]
    exact h0.2.2 j hj
  refine ⟨hu,hv,ht.1,ht.2.1,ht.2.2.1,ht.2.2.2.1,?_,?_⟩
  · intro j hj
    exact (hjets j hj).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAC (by positivity)) (zero_lt_one.trans hp).le)
  · intro W hW
    have h1 := hjets 1 (by norm_num)
    have h2 := hjets 2 (by norm_num)
    rw [norm_iteratedFDeriv_one,norm_iteratedFDeriv_one] at h1
    have h2' : ‖fderiv ℝ (fderiv ℝ (FU 0)) x‖+‖fderiv ℝ (fderiv ℝ (FV 0)) x‖≤
        A*(1+Cd)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
      simpa only [←norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] using h2
    have hh := transported_first_jet_pair_bound (FU 0) (FV 0) DU DV x W hW h1 h2' ht.2.2.2.2
    apply hh.trans
    have hc : Cd+2*A*(1+Cd)≤C := by dsimp [C]; nlinarith
    have hsB := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity : 0≤(Real.exp (-(p*concentrationRate κ)))^(m-2)))
      (zero_lt_one.trans hp).le
    convert hsB using 1; ring

end RadialPower.ReducedEquations
