import TubeModulationGramEquiv
import PaperTubeModulationScaledNeighborhood
import PaperTubeModulationBackgroundSupply
import PaperReducedActualProjectionGramDecay

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open Matching MatchingGreen LinearInverse ProjectionCell ReducedEquations
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- On a fixed scaled ball, the actual donor scales are O(1/p), all
cross-center ratios stay bounded, and the same-center ratio tends uniformly
to one. The parameter derivative bound is derived from actual matching. -/
theorem actual_background_scaled_scale_control {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ ρ H Cg Cr m l u σ η Cd : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    {K K₀ : Set (Fin N → E)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations N Ω) (hConv : Convex ℝ K)
    (hK₀ : IsCompact K₀) (hK₀inside : K₀⊆interior K)
    {R q : ℝ} (hR : 0 ≤ R) (hq : 0 < q) {χ ζ : ℝ → ℝ} :
    ∃P D : ℝ,0 < P ∧ 0 < D ∧ ∀p κ : ℝ,P≤p → κ∈Icc k₀ k₁ →
      ∀d : K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
      (∀ξ,(d ξ).p=p) → (∀ξ,(d ξ).κ=κ) →
      ∀F : BackgroundFamilySupply d χ ζ σ η Cd,∀ξ₀ : K,(ξ₀ : Fin N → E)∈K₀ →
      let δ₀ := fun i => Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1))
      (∀i,0 < δ₀ i ∧ δ₀ i≤D/p) ∧
      ∀t : Fin N×Fin 2 → ℝ,‖t‖≤R/p →
        physicalCenterMap p δ₀ ξ₀ t∈interior K ∧
        (∀i j,δ₀ i/Real.exp (-(p*concentrationRate κ+
          (F.Z (physicalCenterMap p δ₀ ξ₀ t) j).1))≤Real.exp (2*H)) ∧
        ∀i,|δ₀ i/Real.exp (-(p*concentrationRate κ+
          (F.Z (physicalCenterMap p δ₀ ξ₀ t) i).1))-1|≤q := by
  obtain ⟨P₀,_H,M,hP₀,_hH,hM,hScale⟩ :=
    actual_matching_scale_ratios hΩ hb hg hJ hk₀ hk hK hsub
  let lam0 : ℝ := k₀/(2*(1+k₁))
  have hlam : 0 < lam0 := (concentrationRate_compact_bounds hk₀
    (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let D : ℝ := Real.exp H/lam0
  have hD : 0 < D := div_pos (Real.exp_pos _) hlam
  let a : ℝ := min (1/M) (q/(Real.exp 1*M))
  have ha : 0 < a := lt_min (div_pos zero_lt_one hM)
    (div_pos hq (mul_pos (Real.exp_pos _) hM))
  obtain ⟨P₁,hP₁,hInside⟩ := uniform_scaled_ball_inside hK₀ isOpen_interior hK₀inside
    hD.le hR ha
  refine ⟨max P₀ P₁,D,(zero_lt_one.trans hP₀).trans_le (le_max_left _ _),hD,?_⟩
  intro p κ hp hκ d hdp hdk F ξ₀ hξ₀ δ₀
  have hp0 : 0 < p := (zero_lt_one.trans hP₀).trans_le ((le_max_left _ _).trans hp)
  have hδ (i) : 0 < δ₀ i ∧ δ₀ i≤D/p := by
    refine ⟨Real.exp_pos _,?_⟩
    exact shifted_concentration_scale_reciprocal hp0 hlam
      (concentrationRate_compact_bounds hk₀ hκ).2.1 ((d ξ₀).hz i).1
  have hnear (ξ) (hξ : ξ∈K) : ∀ᶠβ in 𝓝 ξ,
      ‖F.Z β-leadingConfiguration κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) β‖≤1 ∧
      matchingSystem p κ (canonicalRobin hΩ hb hg)
        (fun x q=>canonicalGreen hΩ hb hg (x,q)) β (F.Z β)=0 := by
    simpa only [hdp,hdk] using F.hmatching ⟨ξ,hξ⟩
  have hRat := (hScale p κ ((le_max_left _ _).trans hp) hκ F.Z K hConv
    (Subset.refl K) hnear).2.2
  refine ⟨hδ,?_⟩
  intro t ht
  obtain ⟨hX,hdist⟩ := hInside p ((le_max_right _ _).trans hp) δ₀
    (fun i=>(hδ i).1.le) (fun i=>(hδ i).2) ξ₀ hξ₀ t ht
  let X := physicalCenterMap p δ₀ ξ₀ t
  let β : K := ⟨X,interior_subset hX⟩
  have hZcur : F.Z X=(d β).z := F.hZbase β
  refine ⟨hX,?_,?_⟩
  · intro i j
    change δ₀ i/Real.exp (-(p*concentrationRate κ+(F.Z X j).1))≤_
    rw [hZcur]
    dsimp only [δ₀]
    rw [←Real.exp_sub]
    apply Real.exp_le_exp.mpr
    linarith [(abs_le.mp ((d ξ₀).hz i).1).1,(abs_le.mp ((d β).hz j).1).2]
  · intro i
    have hd : ‖(ξ₀ : Fin N → E)-X‖≤a := by
      simpa only [X,norm_sub_rev] using hdist
    have hsmall : M*‖(ξ₀ : Fin N → E)-X‖≤1 := by
      have hma : M*a≤1 := by
        have hh := (le_div_iff₀ hM).mp (min_le_left (1/M) (q/(Real.exp 1*M)))
        simpa only [a,mul_comm] using hh
      exact (mul_le_mul_of_nonneg_left hd hM.le).trans hma
    have hr := (hRat X (interior_subset hX) ξ₀ ξ₀.property i).2.2 hsmall
    simp only [physicalMatchingL,F.hZbase ξ₀] at hr
    have hEa : Real.exp 1*M*a≤q :=
      (mul_comm a (Real.exp 1*M)) ▸
        (le_div_iff₀ (mul_pos (Real.exp_pos 1) hM)).mp
          (min_le_right (1/M) (q/(Real.exp 1*M)))
    exact hr.trans ((mul_le_mul_of_nonneg_left hd
      (mul_nonneg (Real.exp_pos _).le hM.le)).trans hEa)

end PlanarArxiv.Construction
