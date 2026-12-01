import PaperTubeModulationOriginalFamily
import PaperTubePeakCenterSeparation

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
  NonlinearFixedPoint ProjectionCell TransportCorrection ReducedEquations TubeModulation
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Within a fixed labeled configuration neighborhood the actual corrected
family is injective. The second center need not lie in the compact set of
base centers: its coarse label proximity and equality of physical fields
put it inside the genuine modulation uniqueness ball. -/
theorem actual_corrected_family_labeled_injective {N : ℕ} {Ω : Set E}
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
    ∃s P : ℝ,0 < s ∧ 0 < P ∧ ∀p : ℝ,P ≤ p →
      ∀A : ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ K,
      ∀κ : Icc k₀ k₁,∀ξ β : K,(ξ : Fin N → E)∈Ks →
      (∀i,‖β.val i-ξ.val i‖ ≤ s) →
      (A.a (κ,ξ)).correctedClosedPair=(A.a (κ,β)).correctedClosedPair → ξ=β := by
  classical
  have hχb : ∀s,|χ s| ≤ 1 := fun s=>by rw [abs_of_nonneg (hχ01 s).1]; exact (hχ01 s).2
  obtain ⟨s,PP,D,hs,hPP,hD,hPeak⟩ := actual_equal_fields_centers_scaled_close
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb (hχ.of_le (by norm_cast)) hnear hχone
    (fun r hr=>hχcut r (by linarith)) hCcorr
  obtain ⟨ζ,hζ,hζabs,hone,hcut⟩ := exists_unique_zero_transport_cutoff hρ
  obtain ⟨PM,CM,r₀,r₁,hPM,_hCM,hr₀,hr₁,hMod⟩ := actual_background_modulation_sum
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCg
    hK hConv hsub hKs hKssub hinside hsep hσ hσ2 hη hη1 hηm
    (hχ.of_le (by norm_num)) hnear hχ01 hχcut hζ.continuous hζabs hone hcut
  obtain ⟨PS,_hPS,hSmall⟩ := actual_concentration_contraction_threshold
    (M:=max Ccorr D) (D:=0) (C₀:=min r₀ r₁) hk₀ hk hη
    (hCcorr.trans_le (le_max_left _ _)) le_rfl (lt_min hr₀ hr₁)
  refine ⟨s,max PP (max PM PS),hs,hPP.trans_le (le_max_left _ _),?_⟩
  intro p hp A κ ξ β hξ hcoarse heq
  have hpP : PP ≤ p := (le_max_left _ _).trans hp
  have hpM : PM ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpS : PS ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  have hp0 : 0 < p := hPP.trans_le hpP
  let z := (A.a (κ,ξ)).correctedClosedPair
  let eps := (Real.exp (-(p*concentrationRate κ)))^η
  have heps : 0 ≤ eps := Real.rpow_nonneg (Real.exp_pos _).le _
  have hcSmall : Ccorr*eps ≤ r₀/p := by
    apply (mul_le_mul_of_nonneg_right (le_max_left Ccorr D) heps).trans
    exact (hSmall p κ hpS κ.property).2.1.trans
      (div_le_div_of_nonneg_right (min_le_left _ _) hp0.le)
  have hDsmall : D*eps ≤ r₁/p := by
    apply (mul_le_mul_of_nonneg_right (le_max_right Ccorr D) heps).trans
    exact (hSmall p κ hpS κ.property).2.1.trans
      (div_le_div_of_nonneg_right (min_le_right _ _) hp0.le)
  have hz : ‖z.1-(A.d (κ,ξ)).closedU‖+‖z.2-(A.d (κ,ξ)).closedV‖ ≤ r₀/p := by
    have hh := (A.a (κ,ξ)).closedPair_sum_norm
    rw [A.hdp,A.hdk] at hh
    simpa only [z,ActualNonlinearCorrection.correctedClosedPair,Prod.fst_add,Prod.snd_add,
      add_sub_cancel_left] using hh.trans hcSmall
  obtain ⟨v,_hv,_hinv,_hball,_hdis,_hres,_horth,hUnique⟩ :=
    (hMod p hpM A.d A.hdp A.hdk A.hdx (fun t=>(A.htube t).le) κ ξ hξ).2.2 z hz
  have hξv : ξ=v := by
    apply hUnique ξ
    · simp only [sub_self,Pi.zero_apply,WithLp.ofLp_zero,mul_zero]
      change ‖(0 : Fin N × Fin 2 → ℝ)‖ ≤ r₁/p
      rw [norm_zero]
      exact div_nonneg hr₁.le hp0.le
    · exact (A.a (κ,ξ)).correctedClosedPair_moments
  have hβv : β=v := by
    apply hUnique β
    · have hh := hPeak (A.d (κ,ξ)) (A.d (κ,β)) (by simpa only [A.hdp] using hpP)
        (by simp only [A.hdp]) (by simp only [A.hdk]) (A.a (κ,ξ)) (A.a (κ,β))
        (by simpa only [A.hdx] using hcoarse) heq
      simp only [A.hdp,A.hdk,A.hdx] at hh
      exact hh.trans hDsmall
    · change ∀μ, (∫x in Ω,(A.d (κ,β)).testingWeight χ μ x*
        (closedDatumExtension z.1 x+closedDatumExtension z.2 x-
          ((A.d (κ,β)).sumU x+(A.d (κ,β)).sumV x)))=0
      rw [show z=(A.a (κ,β)).correctedClosedPair from heq]
      exact (A.a (κ,β)).correctedClosedPair_moments
  exact hξv.trans hβv.symm

end PlanarArxiv.Construction
