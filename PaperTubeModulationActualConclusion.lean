import TubeModulationGramEquiv
import PaperTubeModulationActualZero
import TubeModulationPhysicalSelection
import PaperTubeModulationLiteralMoments

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell TransportCorrection ConstructedNondegenerate
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {N : ℕ} {Ω : Set E} {hΩ : IsOpen Ω} {hb : Bornology.IsBounded Ω}
  {hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x}
  {k₀ k₁ ρ H Cg Cr m : ℝ} {K : Set (Fin N → E)}

/-- The complete physical-coordinate conclusion for the given background.
The fixed inverse-scaled ball is a genuine neighborhood even at zero
discrepancy. The moments and the residual use only original fields. -/
def ActualBackgroundModulationAt
    (d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ → ℝ) (p κ C r₀ r₁ : ℝ) (ξ₀ : K) : Prop :=
  let δ := fun i=>Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1))
  let inv := fun β : Fin N → E =>
    (fun ν : Fin N×Fin 2 => (p*δ ν.1)⁻¹*(β-ξ₀) ν.1 ν.2)
  {β : Fin N → E | ‖inv β‖ ≤ r₁/p}∈𝓝 (ξ₀ : Fin N → E) ∧
  {β : Fin N → E | ‖inv β‖ ≤ r₁/p}⊆interior K ∧
  ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
    ‖z-((d ξ₀).closedU,(d ξ₀).closedV)‖ ≤ r₀/p →
    ∃ξ : K,(ξ : Fin N → E)∈interior K ∧
      ‖inv ξ‖ ≤ C*‖z-((d ξ₀).closedU,(d ξ₀).closedV)‖ ∧
      ‖inv ξ‖ ≤ r₁/p ∧
      (∀i,‖(ξ : Fin N → E) i-(ξ₀ : Fin N → E) i‖ ≤ C*p*δ i*‖z-((d ξ₀).closedU,(d ξ₀).closedV)‖) ∧
      ‖z-((d ξ).closedU,(d ξ).closedV)‖ ≤ C*‖z-((d ξ₀).closedU,(d ξ₀).closedV)‖ ∧
      (∀μ : Fin N×Fin 2,∫x in Ω,(d ξ).testingWeight χ μ x*
        (closedDatumExtension z.1 x+closedDatumExtension z.2 x-((d ξ).sumU x+(d ξ).sumV x))=0) ∧
      ∀β : K,‖inv β‖ ≤ r₁/p →
        (∀μ : Fin N×Fin 2,∫x in Ω,(d β).testingWeight χ μ x*
          (closedDatumExtension z.1 x+closedDatumExtension z.2 x-((d β).sumU x+(d β).sumV x))=0) → β=ξ

/-- Physical-coordinate form of the genuine analytic contraction, for any
already chosen background supply. Constants remain before that choice. -/
theorem actual_background_family_physical_modulation
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {l u σ η Cd : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K₀ : Set (Fin N → E)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hsub : K⊆admissibleConfigurations N Ω) (hK₀ : IsCompact K₀) (hK₀sub : K₀⊆interior K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ ζ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχ01 : ∀s,χ s∈Icc (0 : ℝ) 1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hζ : Continuous ζ) (hζabs : ∀s≥0,|ζ s| ≤ 1)
    (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0)
    (hCd : 0 ≤ Cd) :
    ∃P C r₀ r₁ : ℝ,0 < P ∧ 0 < C ∧ 0 < r₀ ∧ 0 < r₁ ∧ ∀p κ : ℝ,
    P ≤ p → κ∈Icc k₀ k₁ →
    ∀d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
    (∀ξ,(d ξ).p=p) → (∀ξ,(d ξ).κ=κ) → (∀ξ,(d ξ).ξ=ξ) →
    ∀_F : BackgroundFamilySupply d χ ζ σ η Cd,∀ξ₀ : K,(ξ₀ : Fin N → E)∈K₀ →
      ActualBackgroundModulationAt d χ p κ C r₀ r₁ ξ₀ := by
  obtain ⟨P,M,r₀,Cw,hP,hM,hr₀,hCw,hZero⟩ := actual_background_family_scaled_zero
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hConv hsub hK₀ hK₀sub
    hinside hsep hχ hnear hχ01 hχcut hζ hζabs hone hcut hCd
  let J := ‖(nativeConfigurationCoordinates N).toContinuousLinearMap‖
  have hJ0 : 0 ≤ J := norm_nonneg _
  let C := 1+M+J*M+Cw*M
  have hC : 0 < C := by dsimp only [C]; positivity
  have hMC : M ≤ C := by dsimp only [C]; nlinarith [mul_nonneg hJ0 hM.le]
  have hJC : J*M ≤ C := by dsimp only [C]; nlinarith
  have hRC : 1+Cw*M ≤ C := by dsimp only [C]; nlinarith [mul_nonneg hJ0 hM.le]
  refine ⟨P,C,r₀,M*r₀,hP,hC,hr₀,mul_pos hM hr₀,?_⟩
  intro p κ hp hκ d hdp hdk hdx F ξ₀ hξ₀
  have hp0 : 0 < p := hP.trans_le hp
  let δ := fun i=>Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1))
  have hδ : ∀i,0 < δ i := fun _=>Real.exp_pos _
  obtain ⟨hmap,hChosen⟩ := hZero p κ hp hκ d hdp hdk hdx F ξ₀ hξ₀
  change {β : Fin N → E | ‖(physicalCenterEquiv hp0 δ hδ).symm (β-ξ₀)‖ ≤ M*r₀/p}∈𝓝 (ξ₀ : Fin N → E) ∧
    {β : Fin N → E | ‖(physicalCenterEquiv hp0 δ hδ).symm (β-ξ₀)‖ ≤ M*r₀/p}⊆interior K ∧ _
  refine ⟨physical_scaled_ball_mem_nhds hp0 δ hδ ξ₀ (by positivity),?_,?_⟩
  · intro β hβ
    have hh := hmap ((physicalCenterEquiv hp0 δ hδ).symm (β-ξ₀)) hβ
    change physicalCenterMap p δ ξ₀ ((physicalCenterEquiv hp0 δ hδ).symm (β-ξ₀))∈interior K at hh
    rwa [physicalCenterMap_inverse] at hh
  · intro z hz
    have hz' : ‖z-F.B ξ₀‖ ≤ r₀/p := by simpa only [F.hBbase] using hz
    obtain ⟨_hNhds,ξ,hξ,hInv,hMove,hMoment,hRes,hUnique⟩ :=
      scaled_modulation_zero_to_physical hp0 δ hδ hM hr₀ ξ₀ (interior K)
        (closedIntegralCLM hΩ hb) F.Q F.B z hz' hmap (hChosen z hz')
    let ξK : K := ⟨ξ,interior_subset hξ⟩
    refine ⟨ξK,hξ,?_,?_,?_,?_,?_,?_⟩
    · have hh := hInv.trans (mul_le_mul_of_nonneg_right hMC (norm_nonneg _))
      rw [F.hBbase] at hh
      exact hh
    · exact hInv.trans (by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hz' hM.le)
    · intro i
      have hh := (hMove i).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJC hp0.le) (hδ i).le)
        (norm_nonneg _))
      simpa only [F.hBbase,J] using hh
    · have hh := hRes.trans (mul_le_mul_of_nonneg_right hRC (norm_nonneg _))
      change ‖z-F.B ξK‖ ≤ C*‖z-F.B ξ₀‖ at hh
      simpa only [F.hBbase] using hh
    · intro μ
      rw [←F.modulation_moment_eq_integral ξK z μ]
      exact congrFun hMoment μ
    · intro β hβ hzero
      apply Subtype.ext
      apply hUnique β hβ
      funext μ
      rw [F.modulation_moment_eq_integral β z μ]
      exact hzero μ

/-- No ambient parameter family is assumed: the original data first
construct it, then the actual contraction gives literal physical moments
and unique modulation on one fixed positive scaled neighborhood. -/
theorem actual_background_modulation
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {l u σ η : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2+σ < m) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K₀ : Set (Fin N → E)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hsub : K⊆admissibleConfigurations N Ω) (hK₀ : IsCompact K₀) (hK₀sub : K₀⊆interior K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχ01 : ∀s,χ s∈Icc (0 : ℝ) 1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hζ : Continuous ζ) (hζabs : ∀s≥0,|ζ s| ≤ 1)
    (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0) :
    ∃P C r₀ r₁ : ℝ,0 < P ∧ 0 < C ∧ 0 < r₀ ∧ 0 < r₁ ∧ ∀p≥P,
    ∀d : (Icc k₀ k₁×K) → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
    (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
    (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) t.2‖ ≤ 1) →
    ∀κ : Icc k₀ k₁,∀ξ₀ : K,(ξ₀ : Fin N → E)∈K₀ →
      ActualBackgroundModulationAt (fun ξ=>d (κ,ξ)) χ p κ C r₀ r₁ ξ₀ := by
  have hχb : ∀s,|χ s| ≤ 1 := fun s=>by
    rw [abs_of_nonneg (hχ01 s).1]
    exact (hχ01 s).2
  obtain ⟨PB,Cd,hPB,hCd,hSupply⟩ := actual_background_parameter_family
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) (Cg:=Cg) (Cr:=Cr)
    hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hK hsub hinside hsep hσ hσ2 hη hη1 hηm
    hχ hnear hχb hχcut hζabs hone hcut
  obtain ⟨PZ,C,r₀,r₁,_hPZ,hC,hr₀,hr₁,hPhysical⟩ := actual_background_family_physical_modulation
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) (σ:=σ) (η:=η)
    hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hρ hH hCg hCr hK hConv hsub hK₀ hK₀sub
    hinside hsep hχ hnear hχ01 hχcut hζ hζabs hone hcut hCd.le
  refine ⟨max PB PZ,C,r₀,r₁,hPB.trans_le (le_max_left _ _),hC,hr₀,hr₁,?_⟩
  intro p hp d hdp hdk hdx htube κ ξ₀ hξ₀
  obtain ⟨F⟩ := hSupply p ((le_max_left _ _).trans hp) d hdp hdk hdx htube κ
  exact hPhysical p κ ((le_max_right _ _).trans hp) κ.property (fun ξ=>d (κ,ξ))
    (fun ξ=>hdp (κ,ξ)) (fun ξ=>hdk (κ,ξ)) (fun ξ=>hdx (κ,ξ)) F ξ₀ hξ₀

/-- The manuscript pair norm is the sum of the component supremum norms.
Both the smallness premise and the residual estimate use that convention. -/
def ActualBackgroundModulationSumAt
    (d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K)
    (χ : ℝ → ℝ) (p κ C r₀ r₁ : ℝ) (ξ₀ : K) : Prop :=
  let δ := fun i=>Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1))
  let inv := fun β : Fin N → E =>
    (fun ν : Fin N×Fin 2 => (p*δ ν.1)⁻¹*(β-ξ₀) ν.1 ν.2)
  {β : Fin N → E | ‖inv β‖ ≤ r₁/p}∈𝓝 (ξ₀ : Fin N → E) ∧
  {β : Fin N → E | ‖inv β‖ ≤ r₁/p}⊆interior K ∧
  ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
    ‖z.1-(d ξ₀).closedU‖+‖z.2-(d ξ₀).closedV‖ ≤ r₀/p →
    ∃ξ : K,(ξ : Fin N → E)∈interior K ∧
      ‖inv ξ‖ ≤ C*(‖z.1-(d ξ₀).closedU‖+‖z.2-(d ξ₀).closedV‖) ∧
      ‖inv ξ‖ ≤ r₁/p ∧
      (∀i,‖(ξ : Fin N → E) i-(ξ₀ : Fin N → E) i‖ ≤ C*p*δ i*(‖z.1-(d ξ₀).closedU‖+‖z.2-(d ξ₀).closedV‖)) ∧
      ‖z.1-(d ξ).closedU‖+‖z.2-(d ξ).closedV‖ ≤
        C*(‖z.1-(d ξ₀).closedU‖+‖z.2-(d ξ₀).closedV‖) ∧
      (∀μ : Fin N×Fin 2,∫x in Ω,(d ξ).testingWeight χ μ x*
        (closedDatumExtension z.1 x+closedDatumExtension z.2 x-((d ξ).sumU x+(d ξ).sumV x))=0) ∧
      ∀β : K,‖inv β‖ ≤ r₁/p →
        (∀μ : Fin N×Fin 2,∫x in Ω,(d β).testingWeight χ μ x*
          (closedDatumExtension z.1 x+closedDatumExtension z.2 x-((d β).sumU x+(d β).sumV x))=0) → β=ξ

/-- Conversion to the manuscript norm loses only a factor two in the
uniform bound, leaving the positive uniqueness neighborhood unchanged. -/
theorem ActualBackgroundModulationAt.to_sum
    {d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K}
    {χ : ℝ → ℝ} {p κ C r₀ r₁ : ℝ} {ξ₀ : K}
    (h : ActualBackgroundModulationAt d χ p κ C r₀ r₁ ξ₀)
    (hp : 0 ≤ p) (hC : 0 ≤ C) :
    ActualBackgroundModulationSumAt d χ p κ (2*C) r₀ r₁ ξ₀ := by
  obtain ⟨hN,hIn,hZero⟩ := h
  refine ⟨hN,hIn,?_⟩
  intro z hz
  let a := ‖z-((d ξ₀).closedU,(d ξ₀).closedV)‖
  let b := ‖z.1-(d ξ₀).closedU‖+‖z.2-(d ξ₀).closedV‖
  have hab : a ≤ b := by
    change max ‖z.1-(d ξ₀).closedU‖ ‖z.2-(d ξ₀).closedV‖ ≤ _
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hb : 0 ≤ b := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCab : C*a ≤ (2*C)*b :=
    (mul_le_mul_of_nonneg_left hab hC).trans
      (mul_le_mul_of_nonneg_right (by linarith) hb)
  obtain ⟨ξ,hξ,hInv,hBall,hMove,hRes,hMom,hUnique⟩ := hZero z (hab.trans hz)
  refine ⟨ξ,hξ,hInv.trans hCab,hBall,?_,?_,hMom,hUnique⟩
  · intro i
    have hδ : 0 ≤ Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1)) := (Real.exp_pos _).le
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCab hp) hδ
    exact (hMove i).trans (by convert hh using 1 <;> ring)
  · have hsum : ‖z.1-(d ξ).closedU‖+‖z.2-(d ξ).closedV‖ ≤
        2*‖z-((d ξ).closedU,(d ξ).closedV)‖ := by
      have h₁ := norm_fst_le (z-((d ξ).closedU,(d ξ).closedV))
      have h₂ := norm_snd_le (z-((d ξ).closedU,(d ξ).closedV))
      change ‖z.1-(d ξ).closedU‖ ≤ _ at h₁
      change ‖z.2-(d ξ).closedV‖ ≤ _ at h₂
      linarith
    have hh := mul_le_mul_of_nonneg_left (hRes.trans (mul_le_mul_of_nonneg_left hab hC))
      (by norm_num : (0 : ℝ) ≤ 2)
    exact hsum.trans (by simpa only [mul_assoc] using hh)

/-- Final actual endpoint with the original sum-of-components norm. The
background supply and all derivative estimates are constructed internally. -/
theorem actual_background_modulation_sum
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {l u σ η : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2+σ < m) (hρ : 0 < ρ)
    (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    {K₀ : Set (Fin N → E)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hsub : K⊆admissibleConfigurations N Ω) (hK₀ : IsCompact K₀) (hK₀sub : K₀⊆interior K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ ζ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχ01 : ∀s,χ s∈Icc (0 : ℝ) 1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hζ : Continuous ζ) (hζabs : ∀s≥0,|ζ s| ≤ 1)
    (hone : ∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut : ∀s,7*ρ/2 ≤ s → ζ s=0) :
    ∃P C r₀ r₁ : ℝ,0 < P ∧ 0 < C ∧ 0 < r₀ ∧ 0 < r₁ ∧ ∀p≥P,
    ∀d : (Icc k₀ k₁×K) → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
    (∀t,(d t).p=p) → (∀t,(d t).κ=t.1) → (∀t,(d t).ξ=t.2) →
    (∀t,‖(d t).z-leadingConfiguration t.1 (canonicalRobin hΩ hb hg)
      (fun x q=>canonicalGreen hΩ hb hg (x,q)) t.2‖ ≤ 1) →
    ∀κ : Icc k₀ k₁,∀ξ₀ : K,(ξ₀ : Fin N → E)∈K₀ →
      ActualBackgroundModulationSumAt (fun ξ=>d (κ,ξ)) χ p κ C r₀ r₁ ξ₀ := by
  obtain ⟨P,C,r₀,r₁,hP,hC,hr₀,hr₁,hActual⟩ := actual_background_modulation
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr
    hK hConv hsub hK₀ hK₀sub hinside hsep hσ hσ2 hη hη1 hηm
    hχ hnear hχ01 hχcut hζ hζabs hone hcut
  refine ⟨P,2*C,r₀,r₁,hP,by positivity,hr₀,hr₁,?_⟩
  intro p hp d hdp hdk hdx htube κ ξ₀ hξ₀
  exact (hActual p hp d hdp hdk hdx htube κ ξ₀ hξ₀).to_sum (hP.trans_le hp).le hC.le

end PlanarArxiv.Construction
