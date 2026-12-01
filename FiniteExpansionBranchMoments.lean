import FiniteExpansionMomentObservables
import FiniteExpansionBranchIdentification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

/-- Actual radial masses and logarithmic moments, evaluated on the actual
implicit branch. The two pairs are ordered by the source equations. -/
def Solution.squaredBranchMoments {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (z : SquaredBranchParameter) : (ℝ×ℝ)×(ℝ×ℝ) :=
  let y := sol.squaredBranch hs z
  (((sol.complexPotentialDataV hs).squaredMass (z.1.1,y.2),
    (sol.complexPotentialDataU hs).squaredMass (z.1.2,y.1)),
   ((sol.complexPotentialDataV hs).squaredLogMoment (z.1.1,y.2),
    (sol.complexPotentialDataU hs).squaredLogMoment (z.1.2,y.1)))

theorem Solution.squaredBranchMoments_contDiffAt {s : ℝ} (sol : Solution s)
    (hs : FiniteMass sol) (N : ℕ) : ContDiffAt ℝ N (sol.squaredBranchMoments hs) 0 := by
  let gu := fun z : SquaredBranchParameter => (z.1.2,(sol.squaredBranch hs z).1)
  let gv := fun z : SquaredBranchParameter => (z.1.1,(sol.squaredBranch hs z).2)
  have hgu : ContDiffAt ℝ N gu 0 :=
    contDiffAt_fst.snd.prodMk (sol.squaredBranch_contDiffAt hs N).fst
  have hgv : ContDiffAt ℝ N gv 0 :=
    contDiffAt_fst.fst.prodMk (sol.squaredBranch_contDiffAt hs N).snd
  have hU : gu 0=0 := by simp only [gu,Prod.fst_zero,Prod.snd_zero,sol.squaredBranch_zero hs]; rfl
  have hV : gv 0=0 := by simp only [gv,Prod.fst_zero,Prod.snd_zero,sol.squaredBranch_zero hs]; rfl
  obtain ⟨hmu,hlu,hmv,hlv⟩ := sol.actual_squaredMoments_contDiffAt hs N
  rw [←hU] at hmu hlu
  rw [←hV] at hmv hlv
  exact ((hmv.comp 0 hgv).prodMk (hmu.comp 0 hgu)).prodMk
    ((hlv.comp 0 hgv).prodMk (hlu.comp 0 hgu))

end RadialShooting

namespace RadialPower

/-- The smooth branch observables are the literal mass and log-moment
integrals of every actual nearby finite-power solution. -/
theorem squaredBranchMoments_match_power_family
    (family : ∀ s, RadialShooting.Solution s) {s : ℝ}
    (hs : s ∈ RadialShooting.finiteMassParameters family) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q σ : ℝ,
      0 < p → 0 < q → 1/p ≤ δ → 1/q ≤ δ → |σ-s| ≤ δ →
      ∀ a : PowerSolution p q σ,
      (family s).squaredBranchMoments hs ((Real.sqrt (1/p),Real.sqrt (1/q)),σ-s)=
        ((∫ r in Ioi 0,r*powerSource p (a.v r),∫ r in Ioi 0,r*powerSource q (a.u r)),
         (∫ r in Ioi 0,r*Real.log r*powerSource p (a.v r),
          ∫ r in Ioi 0,r*Real.log r*powerSource q (a.u r))) := by
  obtain ⟨δ,hδ,hmatch⟩ := squaredBranch_matches_power_family family hs
  refine ⟨δ,hδ,?_⟩
  intro p q σ hp hq hpd hqd hσ a
  let z : RadialShooting.SquaredBranchParameter := ((Real.sqrt (1/p),Real.sqrt (1/q)),σ-s)
  let y := (family s).squaredBranch hs z
  have he := hmatch p q σ hp hq hpd hqd hσ a
  have hU := ((family s).complexPotentialDataU hs).squaredMoments_of_power_profile hq
    (Real.sq_sqrt (one_div_pos.mpr hq).le) a.u y.1 (fun r => (he r).1)
  have hV := ((family s).complexPotentialDataV hs).squaredMoments_of_power_profile hp
    (Real.sq_sqrt (one_div_pos.mpr hp).le) a.v y.2 (fun r => (he r).2)
  change ((((family s).complexPotentialDataV hs).squaredMass (Real.sqrt (1/p),y.2),
    ((family s).complexPotentialDataU hs).squaredMass (Real.sqrt (1/q),y.1)),
    (((family s).complexPotentialDataV hs).squaredLogMoment (Real.sqrt (1/p),y.2),
    ((family s).complexPotentialDataU hs).squaredLogMoment (Real.sqrt (1/q),y.1))) = _
  rw [hU.1,hU.2,hV.1,hV.2]

end RadialPower

#print axioms RadialShooting.Solution.squaredBranchMoments_contDiffAt
#print axioms RadialPower.squaredBranchMoments_match_power_family
