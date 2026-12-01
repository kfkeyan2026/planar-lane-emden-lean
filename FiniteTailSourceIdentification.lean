import FiniteTailReciprocalCoordinates
import FiniteExpansionProfileUniformIdentification
import FiniteExpansionProfileCompactC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

def finiteSourceMapU (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ :=
  parameterPower (z.1/z.2.1) (finiteProfileMap z.1 z.2.1 z.2.2 r).1

def finiteSourceMapV (z : ℝ×(ℝ×ℝ)) (r : ℝ) : ℝ :=
  parameterPower z.1 (finiteProfileMap z.1 z.2.1 z.2.2 r).2

theorem reciprocal_arguments_match_power_family_uniform
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧ b < κ₀ ∧
      ∀ κ : ℝ, |κ-κ₀| ≤ b → ∀ ρ τ : ℝ,
      0 < ρ → ρ ≤ δ → |τ| ≤ δ →
      ∀ a : PowerSolution (1/ρ) (κ/ρ) (s+τ), ∀ r ≥ 0,
      ((family s).complexPotentialDataU hs).powerArgument
        (((family s).reciprocalCoordinateU hs (ρ,(κ,τ))).2) r=a.u r ∧
      ((family s).complexPotentialDataV hs).powerArgument
        (((family s).reciprocalCoordinateV hs (ρ,(κ,τ))).2) r=a.v r := by
  obtain ⟨δ,b,hδ,hb,hbκ,hmatch⟩ := ratioBranch_matches_power_family_uniform family hs hκ₀
  refine ⟨δ,b,hδ,hb,hbκ,?_⟩
  intro κ hκ ρ τ hρ hρδ hτ a r hr
  have hh := hmatch κ hκ ρ τ hρ hρδ hτ a r hr
  change globalLogWeight (family s).sourceMajorant r*
      (profileExtend (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).1) r).re=
        a.u r-(family s).u r ∧
    globalLogWeight (family s).sourceMajorant r*
      (profileExtend (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).2) r).re=
        a.v r-(family s).v r at hh
  change (family s).u r+globalLogWeight (family s).sourceMajorant r*
      (profileExtend (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).1) r).re=a.u r ∧
    (family s).v r+globalLogWeight (family s).sourceMajorant r*
      (profileExtend (((family s).ratioSquaredBranch hs κ (Real.sqrt ρ,τ)).2) r).re=a.v r
  constructor <;> linarith [hh.1,hh.2]

/-- A whole open three-parameter germ identifies the literal finite sources
with the actual physical IFT branch. Thus arbitrary actual derivatives can
be transferred, not just the value or the central first derivative. -/
theorem finiteSourceMap_matches_reciprocal_germ
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ finiteMassParameters family) {κ₀ : ℝ} (hκ₀ : 0 < κ₀) :
    ∃ δ b : ℝ, 0 < δ ∧ 0 < b ∧
      ∀ z : ℝ×(ℝ×ℝ), 0 < z.1 → z.1 < δ → |z.2.1-κ₀| < b → |z.2.2-s| < δ →
      1 < 1/z.1 ∧ 1 < z.2.1/z.1 ∧ ∀ r ≥ 0,
        (fun y => finiteSourceMapU y r) =ᶠ[𝓝 z]
          (fun y => parameterPower (y.1/y.2.1)
            (((family s).complexPotentialDataU hs).powerArgument
              (((family s).reciprocalCoordinateU hs (y.1,(y.2.1,y.2.2-s))).2) r)) ∧
        (fun y => finiteSourceMapV y r) =ᶠ[𝓝 z]
          (fun y => parameterPower y.1
            (((family s).complexPotentialDataV hs).powerArgument
              (((family s).reciprocalCoordinateV hs (y.1,(y.2.1,y.2.2-s))).2) r)) := by
  obtain ⟨D,B,hD,hB,_hBκ,hmatch⟩ := reciprocal_arguments_match_power_family_uniform family hs hκ₀
  let δ := min D (min (1/2) (κ₀/4))
  let b := min B (κ₀/2)
  have hδ : 0 < δ := lt_min hD (lt_min (by norm_num) (by positivity))
  have hb : 0 < b := lt_min hB (half_pos hκ₀)
  have hpq (y : ℝ×(ℝ×ℝ)) (hy : 0 < y.1) (hyδ : y.1 < δ)
      (hyb : |y.2.1-κ₀| < b) : 1 < 1/y.1 ∧ 1 < y.2.1/y.1 := by
    have hρ1 : y.1 < 1/2 := (hyδ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hρκ : y.1 < κ₀/4 := (hyδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hκlower : κ₀/2 < y.2.1 := by
      have hh := (abs_lt.mp (hyb.trans_le (min_le_right _ _))).1
      linarith
    exact ⟨(lt_div_iff₀ hy).mpr (by linarith), (lt_div_iff₀ hy).mpr (by linarith)⟩
  refine ⟨δ,b,hδ,hb,?_⟩
  intro z hz hzδ hzb hzs
  refine ⟨(hpq z hz hzδ hzb).1,(hpq z hz hzδ hzb).2,?_⟩
  intro r hr
  have he : ∀ᶠ y : ℝ×(ℝ×ℝ) in 𝓝 z,
      0 < y.1 ∧ y.1 < δ ∧ |y.2.1-κ₀| < b ∧ |y.2.2-s| < δ := by
    filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hz),
      continuousAt_fst.eventually (Iio_mem_nhds hzδ),
      (continuousAt_snd.fst.sub continuousAt_const).abs.eventually (Iio_mem_nhds hzb),
      (continuousAt_snd.snd.sub continuousAt_const).abs.eventually (Iio_mem_nhds hzs)]
      with y hy₀ hyδ hyb hys
    exact ⟨hy₀,hyδ,hyb,hys⟩
  have heBoth : ∀ᶠ y : ℝ×(ℝ×ℝ) in 𝓝 z,
      finiteSourceMapU y r=parameterPower (y.1/y.2.1)
        (((family s).complexPotentialDataU hs).powerArgument
          (((family s).reciprocalCoordinateU hs (y.1,(y.2.1,y.2.2-s))).2) r) ∧
      finiteSourceMapV y r=parameterPower y.1
        (((family s).complexPotentialDataV hs).powerArgument
          (((family s).reciprocalCoordinateV hs (y.1,(y.2.1,y.2.2-s))).2) r) := by
    filter_upwards [he] with y hy
    have hyq := hpq y hy.1 hy.2.1 hy.2.2.1
    let a := globalPowerSolution (1/y.1) (y.2.1/y.1) (s+(y.2.2-s)) hyq.1 hyq.2
    have ha := hmatch y.2.1 (hy.2.2.1.le.trans (min_le_left _ _)) y.1 (y.2.2-s)
      hy.1 (hy.2.1.le.trans (min_le_left _ _))
      (hy.2.2.2.le.trans (min_le_left _ _)) a r hr
    have heq : finiteProfileMap y.1 y.2.1 y.2.2 r=(a.u r,a.v r) := by
      have hσ : s+(y.2.2-s)=y.2.2 := by ring
      let T := fun σ => ((globalPowerSolution (1/y.1) (y.2.1/y.1) σ hyq.1 hyq.2).u r,
        (globalPowerSolution (1/y.1) (y.2.1/y.1) σ hyq.1 hyq.2).v r)
      exact (finiteProfileMap_eq y.1 y.2.1 y.2.2 r hyq.1 hyq.2).trans (congrArg T hσ.symm)
    simp [finiteSourceMapU,finiteSourceMapV,heq,ha.1,ha.2]
  exact ⟨heBoth.mono (fun _ h => h.1),heBoth.mono (fun _ h => h.2)⟩

end RadialPower

#print axioms RadialPower.reciprocal_arguments_match_power_family_uniform
#print axioms RadialPower.finiteSourceMap_matches_reciprocal_germ
