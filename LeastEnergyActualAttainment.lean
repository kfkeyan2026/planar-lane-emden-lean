import LeastEnergyActualCompactness
import LeastEnergyLpNorming
import LeastEnergyLpReciprocity
import LeastEnergyNormalizedMinimizer

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarPDE.GreenQuotient
open PlanarPDE.LeastEnergy RadialPower.ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The full-space Green quotient is actually attained. Compactness,
both Holder norming elements, and the true Dirichlet reciprocity are
proved upstream, rather than being additional variational hypotheses. -/
theorem greenQuotient_attained
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hg : ∀x∈frontier Ω, C4GraphBoundaryAt Ω x)
    [IsFiniteMeasure (volume.restrict Ω)] {D r s : ℝ}
    [Fact (1 ≤ ENNReal.ofReal r)] [Fact (1 ≤ ENNReal.ofReal s)]
    (hD : 0 < D) (hr : 1 < r) (hrs : r < s)
    (hdiam : ∀x∈closure Ω, ∀y∈Ω, ‖x-y‖ < D)
    (hne : ∃ f : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ω), f ≠ 0) :
    ∃f : Lp ℝ (ENNReal.ofReal r) (volume.restrict Ω),
      ‖greenLpOperator hΩ hb hg (ENNReal.ofReal r) (ENNReal.ofReal s) f‖ = 1 ∧
      ‖f‖ = greenQuotient hΩ hb hg (ENNReal.ofReal r) (ENNReal.ofReal s) ∧
      0 < greenQuotient hΩ hb hg (ENNReal.ofReal r) (ENNReal.ofReal s) := by
  let rp := r/(r-1)
  let sp := s/(s-1)
  have hs : 1 < s := hr.trans hrs
  have hrrp : r.HolderConjugate rp := Real.HolderConjugate.conjExponent hr
  have hssp : s.HolderConjugate sp := Real.HolderConjugate.conjExponent hs
  have hrp : 1 < rp := hrrp.symm.lt
  have hsp : 1 < sp := hssp.symm.lt
  have hsprp : sp < rp := by
    dsimp [sp,rp]
    apply (div_lt_div_iff₀ (sub_pos.mpr hs) (sub_pos.mpr hr)).mpr
    nlinarith
  let : Fact (1 ≤ ENNReal.ofReal rp) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hrp.le⟩
  let : Fact (1 ≤ ENNReal.ofReal sp) := ⟨by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hsp.le⟩
  let : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal rp) := hrrp.ennrealOfReal
  let : ENNReal.HolderConjugate (ENNReal.ofReal s) (ENNReal.ofReal sp) := hssp.ennrealOfReal
  let T := greenLpOperator hΩ hb hg (ENNReal.ofReal r) (ENNReal.ofReal s)
  let A := greenLpOperator hΩ hb hg (ENNReal.ofReal sp) (ENNReal.ofReal rp)
  let B := realLpPairing (volume.restrict Ω) (ENNReal.ofReal s) (ENNReal.ofReal sp)
  let C := realLpPairing (volume.restrict Ω) (ENNReal.ofReal r) (ENNReal.ofReal rp)
  have hbr := boundedGreenToLp_has_norm_bound hΩ hb hg hD hr hrs hdiam
  have hba := boundedGreenToLp_has_norm_bound hΩ hb hg hD hsp hsprp hdiam
  have hi : Function.Injective T := greenLpOperator_injective hΩ hb hg _ _
    ENNReal.ofReal_ne_top hbr
  have hT0 : T ≠ 0 := by
    intro hz
    obtain ⟨f,hf⟩ := hne
    exact hf (hi (by simp only [hz,zero_apply]))
  obtain ⟨x,hxn,hTx⟩ := compact_norm_attainment_of_norming_pairings T A B C
    (greenLpOperator_isCompact hΩ hb hg hD hr hrs hdiam) hT0
    (realLpPairing_bound _ _ _) (realLpPairing_bound _ _ _)
    (by
      intro y hy
      obtain ⟨g,hgn,hgi⟩ := exists_lp_norming_function (volume.restrict Ω) hssp y hy
      exact ⟨g,hgn,by simpa only [B,realLpPairing_apply] using hgi⟩)
    (by
      intro h hh
      obtain ⟨f,hfn,hfi⟩ := exists_lp_norming_function (volume.restrict Ω) hrrp.symm h hh
      refine ⟨f,hfn,?_⟩
      simpa only [C,realLpPairing_apply,mul_comm] using hfi)
    (fun f g => greenLpOperator_reciprocity hΩ hb hg _ _ _ _
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hbr hba f g)
  exact normalized_quotient_minimizer_of_norm_attainment T hi hT0 hxn hTx

end PlanarPDE.GreenQuotient
