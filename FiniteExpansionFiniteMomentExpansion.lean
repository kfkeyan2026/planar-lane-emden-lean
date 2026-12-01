import FiniteExpansionMomentCoefficient
import FiniteExpansionBranchSourceRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialShooting

def Solution.entireMomentTuple {s : ℝ} (sol : Solution s) : (ℝ×ℝ)×(ℝ×ℝ) :=
  ((∫ r in Ioi 0,r*Real.exp (sol.v r),∫ r in Ioi 0,r*Real.exp (sol.u r)),
   (∫ r in Ioi 0,r*Real.log r*Real.exp (sol.v r),∫ r in Ioi 0,r*Real.log r*Real.exp (sol.u r)))

def Solution.correctorMomentTuple {s : ℝ} (sol : Solution s) (hs : FiniteMass sol)
    (κ : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  ((∫ r in Ioi 0,r*(Real.exp (sol.v r)*((firstCorrector sol hs κ).Y r-sol.v r^2/2)),
    ∫ r in Ioi 0,r*(Real.exp (sol.u r)*((firstCorrector sol hs κ).X r-sol.u r^2/(2*κ)))),
   (∫ r in Ioi 0,r*Real.log r*(Real.exp (sol.v r)*((firstCorrector sol hs κ).Y r-sol.v r^2/2)),
    ∫ r in Ioi 0,r*Real.log r*(Real.exp (sol.u r)*((firstCorrector sol hs κ).X r-sol.u r^2/(2*κ)))))

theorem Solution.ratioBranchMoments_zero {s : ℝ} (sol : Solution s) (hs : FiniteMass sol) (κ : ℝ) :
    sol.ratioBranchMoments hs κ 0=sol.entireMomentTuple := by
  have hz : (((0:ℝ),0/Real.sqrt κ),0)=(0:SquaredBranchParameter) := by ext <;> simp
  simp only [Solution.ratioBranchMoments,Prod.fst_zero,Prod.snd_zero,hz,
    Solution.squaredBranchMoments,sol.squaredBranch_zero hs]
  simp only [ComplexPotentialData.squaredMass_eq_integral,
    ComplexPotentialData.squaredLogMoment_eq_integral,zero_div,
    show (((0:ℝ),(0:LogProfileSpace)))=(0:ComplexPotentialData.SquaredProfileParameter) from rfl,
    ComplexPotentialData.squaredSource_zero]
  rfl

end RadialShooting

namespace RadialPower

def PowerSolution.momentTuple {p q s : ℝ} (a : PowerSolution p q s) : (ℝ×ℝ)×(ℝ×ℝ) :=
  ((∫ r in Ioi 0,r*powerSource p (a.v r),∫ r in Ioi 0,r*powerSource q (a.u r)),
   (∫ r in Ioi 0,r*Real.log r*powerSource p (a.v r),
    ∫ r in Ioi 0,r*Real.log r*powerSource q (a.u r)))

/-- Actual finite-power moment integrals have the correct first-corrector
coefficients and a genuine quadratic remainder, for fixed s and kappa. -/
theorem finite_power_moment_quadratic_expansion (family : ∀ s, RadialShooting.Solution s)
    {s : ℝ} (hs : s ∈ finiteMassParameters family) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
      ∀ a : PowerSolution (1/ρ) (κ/ρ) s,
      ‖a.momentTuple-(family s).entireMomentTuple-ρ • (family s).correctorMomentTuple hs κ‖ ≤ C*ρ^2 := by
  obtain ⟨δ₁,C,hδ₁,hC,hb⟩ := (family s).ratioMoments_quadratic_remainder hs κ
  obtain ⟨δ₂,hδ₂,hmatch⟩ := squaredBranchMoments_match_power_family family hs
  refine ⟨min δ₁ (min δ₂ (κ*δ₂)),C,lt_min hδ₁ (lt_min hδ₂ (mul_pos hκ hδ₂)),hC,?_⟩
  intro ρ hρ hρδ a
  have hρ₂ : ρ ≤ δ₂ := (hρδ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρκ : ρ/κ ≤ δ₂ := (div_le_iff₀ hκ).mpr (by
    simpa only [mul_comm] using (hρδ.trans (min_le_right _ _)).trans (min_le_right _ _))
  have hm := hmatch (1/ρ) (κ/ρ) s (one_div_pos.mpr hρ) (div_pos hκ hρ)
    (by simpa only [one_div_one_div] using hρ₂) (by simpa only [one_div_div] using hρκ)
    (by simpa only [sub_self,abs_zero] using hδ₂.le) a
  have hroot : Real.sqrt (1/(κ/ρ))=Real.sqrt ρ/Real.sqrt κ := by
    rw [one_div_div,Real.sqrt_div hρ.le]
  rw [one_div_one_div,hroot,sub_self] at hm
  have hquad := hb ρ ⟨hρ.le,hρδ.trans (min_le_left _ _)⟩
  rw [(family s).ratioBranchMoments_zero hs κ,
    (family s).ratioMomentCoefficient_eq_firstCorrector_integrals hs hκ] at hquad
  change ‖(family s).squaredBranchMoments hs ((Real.sqrt ρ,Real.sqrt ρ/Real.sqrt κ),0)-
    (family s).entireMomentTuple-ρ • (family s).correctorMomentTuple hs κ‖ ≤ C*ρ^2 at hquad
  rw [hm] at hquad
  exact hquad

end RadialPower

#print axioms RadialShooting.Solution.ratioBranchMoments_zero
#print axioms RadialPower.finite_power_moment_quadratic_expansion
