import LinearMatchedDilationMassBound
import LinearMatchedDilationBounds
import PaperActualForcedRegularity
import PaperResidualActualPotentialIntegral

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine quantitative weighted core masses of the actual projected
weak system. Uniform constants, finite-p dilation bounds, the true star
source norm, actual potential discrepancy and multiplier cancellation are
all supplied internally. The remaining boundary trace is explicit. -/
theorem actual_projected_weighted_mass_bound {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l r R H Cg Cr η σ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l r) (hk₀ : 0<k₀) (hk : k₀≤k₁)
    (hm : 2 < m) (hR : 0 < R) (hH : 0≤H) (hCg : 0≤Cg) (hCr : 0≤Cr)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2) (hσ : 0 < σ) :
    ∃P C : ℝ,0<P ∧ 0<C ∧ ∀p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀hp : 1<p,∀hq : 1<κ*p,∀ξ : Fin N→E,∀z : Fin N→ℝ×ℝ,
      (∀j,|(z j).1|≤H ∧ |(z j).2|≤H) → ∀RU RV : Fin N→E→ℝ,
      ActualProjectionSpec hΩ hbΩ hgraph p κ hp hq ξ z RU RV →
      matchingSystem p κ (canonicalRobin hΩ hbΩ hgraph)
        (fun x y=>canonicalGreen hΩ hbΩ hgraph (x,y)) ξ z=0 →
      ∀i : Fin N,Metric.closedBall (ξ i) R⊆Ω →
      (∀x∈Metric.ball (ξ i) R,|actualErrorU hΩ hbΩ hgraph p κ ξ z i x|+
        |actualErrorV hΩ hbΩ hgraph p κ ξ z i x|≤Cg*‖x-ξ i‖) →
      (∀x∈Metric.ball (ξ i) R,|localRemainderU hΩ hbΩ hgraph p κ hp hq ξ z RU i x|+
        |localRemainderV hΩ hbΩ hgraph p κ hp hq ξ z RV i x|≤
          Cr*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) →
      ∀χ : ℝ→ℝ,ContDiff ℝ 1 χ → (∀ᶠs in 𝓝 (0:ℝ),χ s=1) →
      ∀T : ℝ,(∀s, T ≤ s → χ s=0) →
      (∀j : Fin N,j≠i → Disjoint (Metric.closedBall (ξ i) R) (Metric.ball (ξ j) T)) →
      ∀c : Fin N×Fin 2→ℝ,∀u v f g : E→ℝ,
      ContDiffOn ℝ 1 f Ω → ContDiffOn ℝ 1 g Ω →
      ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      ContinuousOn u (closure Ω) → ContinuousOn v (closure Ω) →
      IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hbΩ hgraph p κ hp hq ξ z RV x*v x+
        (f x+matchedMultiplierSource χ p κ ξ z c x)) u →
      IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hbΩ hgraph p κ hp hq ξ z RU x*u x+
        (g x+matchedMultiplierSource χ p κ ξ z c x)) v →
      ∀M b : ℝ,0≤M → 0≤b → (∀x∈Ω,|u x|+|v x|≤M) →
      (∀θ : ℝ,|u (physicalCircle (ξ i) R θ)|+|v (physicalCircle (ξ i) R θ)|≤b) →
      let A := projectedPotentialU hΩ hbΩ hgraph p κ hp hq ξ z RV
      let B := projectedPotentialV hΩ hbΩ hgraph p κ hp hq ξ z RU
      let K := matchedMultiplierSource χ p κ ξ z c
      let δ := fun j=>Real.exp (-(p*concentrationRate κ+(z j).1))
      let ε := Real.exp (-(p*concentrationRate κ))
      let Su := matchedDilationU p κ hp hq (z i).2 (z i).1 (ξ i)
      let Sv := matchedDilationV p κ hp hq (z i).2 (z i).1 (ξ i)
      |Sv (physicalCircle (ξ i) R 0)*(∫x in Metric.ball (ξ i) R,A x*v x+(f x+K x))+
        Su (physicalCircle (ξ i) R 0)*(∫x in Metric.ball (ξ i) R,B x*u x+(g x+K x))| ≤
      C*(starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g+M*ε^η+b/p) := by
  obtain ⟨P₀,S,D,hP₀,hS,hD,hTests⟩ := uniform_matched_dilation_bounds hJ hk₀ hk hm hH hR
  obtain ⟨P₁,Cp,_hP₁,hCp,hPot⟩ := uniform_actual_potential_integral (n:=N)
    hΩ hbΩ hgraph hJ hk₀ hk hm hη hη1 hηm hR.le hH hCg hCr
  obtain ⟨Cs,hCs,hSource⟩ := actual_source_pair_star_integral (n:=N) hΩ.measurableSet hbΩ hσ
  let C := S*Cs+S*Cp+(2*Real.pi)*R*D+1
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨max P₀ P₁,C,hP₀.trans_le (le_max_left _ _),hC,?_⟩
  intro p κ hpP hκ hp hq ξ z hz RU RV hspec hmatch i hBall hErr hRem
    χ hχ hnear T hcut hdis c u v f g hf hg hfc hgc huc hvc hu hv M b hM hb hval htrace
  dsimp only
  have hp₀ := (le_max_left P₀ P₁).trans hpP
  have hp₁ := (le_max_right P₀ P₁).trans hpP
  obtain ⟨hp2,hq2,hTest⟩ := hTests p κ hp₀ hκ
  have hp0 : 0<p := zero_lt_one.trans hp
  obtain ⟨hScore,hSderiv⟩ := hTest hp hq (z i).2 (z i).1 (hz i).2 (hz i).1 (ξ i)
  have hBallO : Metric.ball (ξ i) R⊆Ω := Metric.ball_subset_closedBall.trans hBall
  have hBallC : Metric.closedBall (ξ i) R⊆closure Ω := hBall.trans subset_closure
  obtain ⟨_hPotI,hPotB⟩ := (hPot p κ hp₁ hκ).2.2 hp hq ξ z hz RU RV hspec hmatch i hBallO hErr hRem
  obtain ⟨hu2,hv2,hpde⟩ := actual_projected_C1_data_classical hΩ hbΩ hgraph p κ hp hq hp2 hq2
    ξ z RU RV hspec hχ hnear c hf hg hfc hgc hu hv huc hvc
  obtain ⟨hA,hB⟩ := actual_projected_potentials_contDiff_one hΩ hbΩ hgraph p κ hp hq hp2 hq2 ξ z RU RV hspec
  have hMass := matched_dilation_weighted_mass_bound hΩ p κ hp hq hp2 hq2 hχ.continuous hcut
    ξ z i hR hBall hdis c hu2 hv2
    (fun x hx=>(hpde x (hBall hx)).1) (fun x hx=>(hpde x (hBall hx)).2)
    (fun _ _=>by ring) (fun _ _=>by ring)
    (hA.continuousOn.mono hBallC) (hB.continuousOn.mono hBallC)
    (hfc.mono hBallC) (hgc.mono hBallC) hS.le hb (div_nonneg hD.le hp0.le)
    hScore (fun x hx=>hval x (hBall hx)) htrace hSderiv
  let δ := fun j=>Real.exp (-(p*concentrationRate κ+(z j).1))
  let Hs := starGauge Ω (residualWeight σ δ ξ) f+starGauge Ω (residualWeight σ δ ξ) g
  let ε := Real.exp (-(p*concentrationRate κ))
  obtain ⟨hSrcI,hSrcB⟩ := hSource δ ξ (fun _=>Real.exp_pos _) f g hfc hgc
  have hSrcCore : (∫x in Metric.ball (ξ i) R,|f x|+|g x|)≤Cs*Hs := by
    exact (setIntegral_mono_set hSrcI
      (Filter.Eventually.of_forall (fun x=>add_nonneg (abs_nonneg (f x)) (abs_nonneg (g x))))
      (Filter.Eventually.of_forall (fun x hx=>hBallO hx))).trans hSrcB
  have hHs : 0≤Hs := add_nonneg
    (continuous_datum_starGauge hbΩ hfc
      (fun x _=>(residualWeight_bounds σ δ ξ (fun _=>Real.exp_pos _) x).1)).2.1
    (continuous_datum_starGauge hbΩ hgc
      (fun x _=>(residualWeight_bounds σ δ ξ (fun _=>Real.exp_pos _) x).1)).2.1
  have hε : 0≤ε^η := Real.rpow_nonneg (Real.exp_pos _).le _
  have hSc : S*Cs≤C := by dsimp [C]; nlinarith [mul_pos hS hCp, mul_pos (mul_pos (by positivity : 0<2*Real.pi) hR) hD]
  have hPc : S*Cp≤C := by dsimp [C]; nlinarith [mul_pos hS hCs, mul_pos (mul_pos (by positivity : 0<2*Real.pi) hR) hD]
  have hDc : (2*Real.pi)*R*D≤C := by dsimp [C]; nlinarith [mul_pos hS hCs,mul_pos hS hCp]
  have hL1 := add_le_add hSrcCore (mul_le_mul_of_nonneg_left hPotB hM)
  have hbound := hMass.trans (add_le_add (mul_le_mul_of_nonneg_left hL1 hS.le) le_rfl)
  calc
    _ ≤ S*(Cs*Hs+M*(Cp*ε^η))+(2*Real.pi)*R*b*(D/p) := hbound
    _ = (S*Cs)*Hs+(S*Cp)*(M*ε^η)+((2*Real.pi)*R*D)*(b/p) := by ring
    _ ≤ C*Hs+C*(M*ε^η)+C*(b/p) := add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hSc hHs)
        (mul_le_mul_of_nonneg_right hPc (mul_nonneg hM hε)))
      (mul_le_mul_of_nonneg_right hDc (div_nonneg hb hp0.le))
    _ = _ := by dsimp [Hs,δ,ε]; ring

end PlanarArxiv.Construction
