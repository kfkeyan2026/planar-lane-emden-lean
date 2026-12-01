import FiniteExpansionBranchSourceRemainder
import FiniteExpansionRatioIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem ratioSources_match_power_family (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      ∀ a : PowerSolution (1/ρ) (κ/ρ) s, ∀ r ≥ 0,
      (family s).ratioSourceV hs κ (Real.sqrt ρ) r=powerSource (1/ρ) (a.v r) ∧
      (family s).ratioSourceU hs κ (Real.sqrt ρ) r=powerSource (κ/ρ) (a.u r) := by
  change FiniteMass (family s) at hs
  obtain ⟨δ,hδ,hmatch⟩ := ratioBranch_matches_power_family family hs hκ
  refine ⟨δ,hδ,?_⟩
  intro ρ hρ hρδ
  have hh := hmatch ρ 0 hρ hρδ (by simpa only [abs_zero] using hδ.le)
  intro a r hr
  let a' : PowerSolution (1/ρ) (κ/ρ) (s+0) :=
    { a with initial_u := by simpa only [add_zero] using a.initial_u }
  have hm := hh a' r hr
  constructor
  · change parameterPower ((Real.sqrt ρ)^2)
      ((family s).v r+weightedProfileReal ((family s).complexPotentialDataV hs)
        (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,0)).2) r)=_
    rw [Real.sq_sqrt hρ.le,hm.2,add_sub_cancel]
    simpa only [one_div_one_div] using parameterPower_inverse_eq_source (one_div_pos.mpr hρ) (a.v r)
  · change parameterPower ((Real.sqrt ρ/Real.sqrt κ)^2)
      ((family s).u r+weightedProfileReal ((family s).complexPotentialDataU hs)
        (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,0)).1) r)=_
    rw [div_pow,Real.sq_sqrt hρ.le,Real.sq_sqrt hκ.le,hm.1,add_sub_cancel]
    simpa only [one_div_div] using parameterPower_inverse_eq_source (div_pos hκ hρ) (a.u r)

theorem finite_power_source_quadratic_remainder (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      ∀ a : PowerSolution (1/ρ) (κ/ρ) s,
      IntegrableOn (fun r => radialSourceWeight r *
        |powerSource (1/ρ) (a.v r)-Real.exp ((family s).v r)-ρ*(family s).coefficientSourceV hs κ r|) (Ioi 0) ∧
      IntegrableOn (fun r => radialSourceWeight r *
        |powerSource (κ/ρ) (a.u r)-Real.exp ((family s).u r)-ρ*(family s).coefficientSourceU hs κ r|) (Ioi 0) ∧
      (∫ r in Ioi 0, radialSourceWeight r *
        |powerSource (1/ρ) (a.v r)-Real.exp ((family s).v r)-ρ*(family s).coefficientSourceV hs κ r|)+
      (∫ r in Ioi 0, radialSourceWeight r *
        |powerSource (κ/ρ) (a.u r)-Real.exp ((family s).u r)-ρ*(family s).coefficientSourceU hs κ r|) ≤ C*ρ^2 := by
  obtain ⟨δ₁,C,hδ₁,hC,hb⟩ := (family s).ratioSources_L1_remainder hs hκ
  obtain ⟨δ₂,hδ₂,hmatch⟩ := ratioSources_match_power_family family hs hκ
  refine ⟨min δ₁ δ₂,C,lt_min hδ₁ hδ₂,hC,?_⟩
  intro ρ hρ hρδ a
  have hh := hb ρ ⟨hρ.le,hρδ.trans (min_le_left _ _)⟩
  have hm := hmatch ρ hρ (hρδ.trans (min_le_right _ _)) a
  have heV : (fun r : Ioi (0:ℝ) => radialSourceWeight r *
      |(family s).ratioSourceV hs κ (Real.sqrt ρ) r-Real.exp ((family s).v r)-ρ*(family s).coefficientSourceV hs κ r|)=
      (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |powerSource (1/ρ) (a.v r)-Real.exp ((family s).v r)-ρ*(family s).coefficientSourceV hs κ r|) := by
    funext r
    rw [(hm r r.property.le).1]
  have heU : (fun r : Ioi (0:ℝ) => radialSourceWeight r *
      |(family s).ratioSourceU hs κ (Real.sqrt ρ) r-Real.exp ((family s).u r)-ρ*(family s).coefficientSourceU hs κ r|)=
      (fun r : Ioi (0:ℝ) => radialSourceWeight r *
        |powerSource (κ/ρ) (a.u r)-Real.exp ((family s).u r)-ρ*(family s).coefficientSourceU hs κ r|) := by
    funext r
    rw [(hm r r.property.le).2]
  rw [heV,heU] at hh
  refine ⟨(integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hh.1,
    (integrableOn_iff_comap_subtypeVal measurableSet_Ioi).mpr hh.2.1,?_⟩
  have hIV := integral_subtype_comap (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi (fun r : ℝ => radialSourceWeight r *
    |powerSource (1/ρ) (a.v r)-Real.exp ((family s).v r)-ρ*(family s).coefficientSourceV hs κ r|)
  have hIU := integral_subtype_comap (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi (fun r : ℝ => radialSourceWeight r *
    |powerSource (κ/ρ) (a.u r)-Real.exp ((family s).u r)-ρ*(family s).coefficientSourceU hs κ r|)
  rw [←hIV,←hIU]
  exact hh.2.2

end RadialPower

#print axioms RadialPower.ratioSources_match_power_family
#print axioms RadialPower.finite_power_source_quadratic_remainder
