import TubeModulationOriginalStatement
import TubeUniquenessActualEnlarged
import TubeUniquenessProjectedEquation
import TubeUniquenessFamilyForce

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace RadialPower.TubeUniqueness
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell ProjectionWeak TransportCorrection ReducedEquations TubeModulation
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every original positive solution in a fixed exponential tube is the
same actual corrected family at a center with zero reduced force.
The background family, moving moments and nonlinear inverse are supplied
internally; no orthogonality or fixed-point premise is imposed on the datum. -/
theorem actual_family_tube_rigidity {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l u σ η ρ H Cg Ccorr Cforce M : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    {K K₀ : Set (Fin N → E)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hsub : K⊆admissibleConfigurations N Ω) (hK₀ : IsCompact K₀) (hK₀sub : K₀⊆interior K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχ01 : ∀s,χ s∈Icc (0 : ℝ) 1) (hχcut : ∀s,2*ρ ≤ s → χ s=0) (hM : 0 < M) :
    ∃P : ℝ,0 < P ∧ ∀p : ℝ,P ≤ p →
      ∀A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K,
      ∀κ : Icc k₀ k₁,∀ξ₀ : K,(ξ₀ : Fin N → E)∈K₀ →
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),∀U V : E → ℝ,
      (∀x : closure Ω,z.1 x=U x ∧ z.2 x=V x) →
      ContDiffOn ℝ 2 U Ω → ContDiffOn ℝ 2 V Ω →
      ContinuousOn U (closure Ω) → ContinuousOn V (closure Ω) →
      EqOn U (fun _=>0) (frontier Ω) → EqOn V (fun _=>0) (frontier Ω) →
      (∀x∈Ω,0 < U x ∧ 0 < V x) →
      (∀x∈Ω,-Laplacian.laplacian U x=(V x)^p ∧ -Laplacian.laplacian V x=(U x)^((κ : ℝ)*p)) →
      ‖z.1-(A.d (κ,ξ₀)).closedU‖+‖z.2-(A.d (κ,ξ₀)).closedV‖ ≤
        M*(Real.exp (-(p*concentrationRate κ)))^η →
      ∃ξ : K,(ξ : Fin N → E)∈interior K ∧
        z=((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)+(A.a (κ,ξ)).closedPair ∧
        (A.a (κ,ξ)).c=0 ∧ A.ambientForce κ ξ=0 := by
  classical
  obtain ⟨ζ,hζ,hζabs,hone,hcut⟩ := exists_unique_zero_transport_cutoff hρ
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by norm_num)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (by norm_cast)
  have hχb : ∀s,|χ s| ≤ 1 := fun s=>by rw [abs_of_nonneg (hχ01 s).1]; exact (hχ01 s).2
  obtain ⟨PM,CM,r₀,_r₁,hPM,hCM,hr₀,_hr₁,hMod⟩ := actual_background_modulation_sum
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) hJ hk₀ hk hm hρ hH hCg hCg hK hConv hsub hK₀ hK₀sub
    hinside hsep hσ hσ2 hη hη1 hηm hχ1 hnear hχ01 hχcut hζ.continuous hζabs hone hcut
  obtain ⟨PU,_hPU,hUnique⟩ := actual_background_enlarged_nonlinear_uniqueness
    (Ccorr:=Ccorr) hΩ hb hg hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep hσ hσ2 hη hη1 hηm
    hχb hχ2 hnear (fun s hs=>hχcut s (by linarith)) (mul_pos hCM hM)
  obtain ⟨PS,_hPS,hSmall⟩ := actual_concentration_contraction_threshold
    (D:=0) hk₀ hk hη hM le_rfl hr₀
  let P := max PM (max PU PS)
  refine ⟨P,hPM.trans_le (le_max_left _ _),?_⟩
  intro p hp A κ ξ₀ hξ₀ z U V ha hU2 hV2 hUc hVc hU0 hV0 hpos he hz
  have hpM : PM ≤ p := (le_max_left _ _).trans hp
  have hpU : PU ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpS : PS ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hzsmall : ‖z.1-(A.d (κ,ξ₀)).closedU‖+‖z.2-(A.d (κ,ξ₀)).closedV‖ ≤ r₀/p :=
    hz.trans (hSmall p κ hpS κ.property).2.1
  obtain ⟨ξ,hξ,_hInv,_hBall,_hDis,hRes,hOrth,_hUniq⟩ :=
    (hMod p hpM A.d A.hdp A.hdk A.hdx (fun t=>(A.htube t).le) κ ξ₀ hξ₀).2.2 z hzsmall
  let W := z-((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)
  have hWsum : ‖W‖ ≤ ‖z.1-(A.d (κ,ξ)).closedU‖+‖z.2-(A.d (κ,ξ)).closedV‖ := by
    change max _ _ ≤ _
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hW : ‖W‖ ≤ (CM*M)*(Real.exp (-((A.d (κ,ξ)).p*concentrationRate (A.d (κ,ξ)).κ)))^η := by
    rw [A.hdp,A.hdk]
    exact (hWsum.trans hRes).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hz hCM.le)
  have hProjected := classical_solution_projected_equation (A.d (κ,ξ)) χ z ha hU2 hV2 hUc hVc
    hU0 hV0 hpos (by simpa only [A.hdp,A.hdk] using he) hOrth
  obtain ⟨hWsame,hC⟩ := hUnique (A.d (κ,ξ)) (by simpa only [A.hdp] using hpU)
    (A.a (κ,ξ)) W 0 hW hProjected
  have hc : (A.a (κ,ξ)).c=0 := hC.symm
  refine ⟨ξ,hξ,?_,hc,chosen_family_force_zero_of_multipliers hρ hχ1 hnear hχcut
    hinside hsep A κ ξ hc⟩
  change z-((A.d (κ,ξ)).closedU,(A.d (κ,ξ)).closedV)=(A.a (κ,ξ)).closedPair at hWsame
  rw [←hWsame]
  abel

end RadialPower.TubeUniqueness
