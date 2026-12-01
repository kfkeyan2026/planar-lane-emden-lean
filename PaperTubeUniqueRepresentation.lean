import PaperTubeLabelRefinement
import PaperTubeUniquenessActualRigidity
import TubeUniquenessOriginalStatement

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators BoundedContinuousFunction NNReal
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
namespace PlanarArxiv.Construction
open RadialPower Matching MatchingGreen Geometric ProjectedLinear LinearInverse
  NonlinearFixedPoint ProjectionCell TransportCorrection ReducedEquations TubeUniqueness
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Every original positive solution in the polynomial tube has exactly
one representation by a zero of the same actual force throughout O.
The paper label diameter is ρ/2, and O and its inner compact set are
chosen before the large-exponent threshold. -/
theorem actual_polynomial_tube_unique_representation {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ m l u σ η ρ H Cg Ccorr Cforce : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    {K Ks : Set (Fin N → E)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hsub : K⊆admissibleConfigurations N Ω) (hKs : IsCompact Ks) (hKssub : Ks⊆interior K)
    (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hnear : ∀ᶠs in 𝓝 (0 : ℝ),χ s=1)
    (hχ01 : ∀s,χ s∈Icc (0 : ℝ) 1)
    (hχone : ∀s,0 ≤ s → s ≤ ρ → χ s=1) (hχcut : ∀s,2*ρ ≤ s → χ s=0)
    (hCcorr : 0 < Ccorr) :
    ∀O : Set (Fin N → E),IsOpen O → O⊆Ks →
      (∀ξ∈O,∀β∈O,∀i,‖β i-ξ i‖ ≤ ρ/2) →
      ∀K₀ : Set (Fin N → E),IsCompact K₀ → K₀⊆O →
      ∃P cstar : ℝ,0 < P ∧ 0 < cstar ∧ ∀p : ℝ,P ≤ p →
      ∀A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K,
      ∀κ : Icc k₀ k₁,∀ξ₀ : K,(ξ₀ : Fin N → E)∈K₀ →
      ∀z : (closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),
      PositiveClassicalPair Ω p ((κ : ℝ)*p) z →
      ‖z.1-(A.d (κ,ξ₀)).closedU‖+‖z.2-(A.d (κ,ξ₀)).closedV‖ ≤ cstar/p^2 →
      ∃!ξ : {ξ : K | (ξ : Fin N → E)∈O},
        A.ambientForce κ ξ.val=0 ∧ z=(A.a (κ,ξ.val)).correctedClosedPair := by
  obtain ⟨s,PI,hs,hPI,hInject⟩ := actual_corrected_family_labeled_injective
    (Cforce:=Cforce) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hK hConv hsub
    hKs hKssub hinside hsep hσ hσ2 hη hη1 hηm hχ hnear hχ01 hχone hχcut hCcorr
  have hχb : ∀t,|χ t| ≤ 1 := fun t=>by rw [abs_of_nonneg (hχ01 t).1]; exact (hχ01 t).2
  obtain ⟨PL,_hPL,hLabels⟩ := actual_equal_fields_refine_labels
    (Cforce:=Cforce) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk (by linarith) hρ hH hCg
    hK hinside hsep hσ.le hσ2 hη hχb hCcorr hs
  intro O hO hOKs hlabel K₀ hK₀ hK₀O
  have hK₀K : K₀⊆interior K := fun ξ hξ=>hKssub (hOKs (hK₀O hξ))
  obtain ⟨PR,cstar,Cmove,hPR,hcstar,_hMove,hRigid⟩ := actual_family_polynomial_tube_rigidity
    (Ccorr:=Ccorr) (Cforce:=Cforce) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg
    hK hConv hsub hK₀ hK₀K hinside hsep hσ hσ2 hη hη1 hηm hχ hnear hχ01 hχcut
  obtain ⟨r,hr,hthick⟩ := hK₀.exists_cthickening_subset_open hO hK₀O
  refine ⟨max PI (max PL (max PR (Cmove/r))),cstar,hPI.trans_le (le_max_left _ _),hcstar,?_⟩
  intro p hp A κ ξ₀ hξ₀ z hz htube
  have hpI : PI ≤ p := (le_max_left _ _).trans hp
  have hpL : PL ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpR : PR ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpM : Cmove/r ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hp0 : 0 < p := hPI.trans_le hpI
  obtain ⟨U,V,ha,hU2,hV2,hUc,hVc,hU0,hV0,hpos,hPDE⟩ := hz
  obtain ⟨ξ,_hξint,hmove,hEq,_hc,hforce⟩ := hRigid p hpR A κ ξ₀ hξ₀ z U V
    ha hU2 hV2 hUc hVc hU0 hV0 hpos hPDE htube
  have hξO : (ξ : Fin N → E)∈O := by
    apply hthick
    apply mem_cthickening_of_dist_le _ (ξ₀ : Fin N → E) r K₀ hξ₀
    rw [dist_eq_norm]
    apply hmove.trans
    apply (div_le_iff₀ hp0).mpr
    have hh := (div_le_iff₀ hr).mp hpM
    linarith
  refine ⟨⟨ξ,hξO⟩,⟨hforce,hEq⟩,?_⟩
  intro β hβ
  apply Subtype.ext
  exact hInject p hpI A κ β.val ξ (hOKs β.property)
    (hLabels p hpL A κ β.val ξ (hlabel β.val β.property ξ hξO) (hβ.2.symm.trans hEq))
    (hβ.2.symm.trans hEq)

end PlanarArxiv.Construction
