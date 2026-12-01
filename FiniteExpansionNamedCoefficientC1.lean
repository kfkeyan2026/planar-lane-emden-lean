import FiniteExpansionMomentCompactC1

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

def momentInitialOffset (s : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) := ((0,0),(s,0))

theorem momentInitialOffset_differentiable (s : ℝ) :
    DifferentiableAt ℝ momentInitialOffset s :=
  (show ContDiffAt ℝ 1 momentInitialOffset s from
    contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)

/-- The actual mass/tail tuple is (a,b,c,d); the third component includes s. -/
def finiteCoefficientMap (ρ κ s : ℝ) : (ℝ×ℝ)×(ℝ×ℝ) :=
  finiteMomentMap ρ κ s+momentInitialOffset s

def entireCoefficientMap (family : ∀ s, RadialShooting.Solution s) (s : ℝ) :
    (ℝ×ℝ)×(ℝ×ℝ) := (family s).entireMomentTuple+momentInitialOffset s

theorem finiteCoefficientMap_eq_named (ρ κ s : ℝ) (hp : 1 < 1/ρ) (hq : 1 < κ/ρ) :
    let a := globalPowerSolution (1/ρ) (κ/ρ) s hp hq
    finiteCoefficientMap ρ κ s=((massA a,massB a),(tailC a,tailD a)) := by
  dsimp only
  simp [finiteCoefficientMap,finiteMomentMap_eq ρ κ s hp hq,momentInitialOffset,
    PowerSolution.momentTuple,massA,massB,tailC,tailD,add_comm]

theorem entireCoefficientMap_eq_integrals (family : ∀ s, RadialShooting.Solution s) (s : ℝ) :
    entireCoefficientMap family s=
      ((∫ r in Ioi 0,r*Real.exp ((family s).v r),∫ r in Ioi 0,r*Real.exp ((family s).u r)),
       (s+∫ r in Ioi 0,r*Real.log r*Real.exp ((family s).v r),
        ∫ r in Ioi 0,r*Real.log r*Real.exp ((family s).u r))) := by
  simp [entireCoefficientMap,Solution.entireMomentTuple,momentInitialOffset,add_comm]

def coefficientC1Remainder (family : ∀ s, RadialShooting.Solution s) (p : ℝ×ℝ) (ρ : ℝ) : ℝ :=
  ‖finiteCoefficientMap ρ p.1 p.2-entireCoefficientMap family p.2-
      ρ • correctorMomentFamily family p.1 p.2‖+
    ‖deriv (finiteCoefficientMap ρ p.1) p.2-deriv (entireCoefficientMap family) p.2-
      ρ • deriv (correctorMomentFamily family p.1) p.2‖

theorem coefficientC1Remainder_eq_moment (family : ∀ s, RadialShooting.Solution s)
    (p : ℝ×ℝ) (ρ : ℝ)
    (hf : DifferentiableAt ℝ (finiteMomentMap ρ p.1) p.2)
    (he : DifferentiableAt ℝ (fun s => (family s).entireMomentTuple) p.2) :
    coefficientC1Remainder family p ρ=momentC1Remainder family p ρ := by
  have hdf : deriv (finiteCoefficientMap ρ p.1) p.2=
      deriv (finiteMomentMap ρ p.1) p.2+deriv momentInitialOffset p.2 :=
    deriv_add hf (momentInitialOffset_differentiable p.2)
  have hde : deriv (entireCoefficientMap family) p.2=
      deriv (fun s => (family s).entireMomentTuple) p.2+deriv momentInitialOffset p.2 :=
    deriv_add he (momentInitialOffset_differentiable p.2)
  unfold coefficientC1Remainder momentC1Remainder
  rw [hdf,hde]
  dsimp only [finiteCoefficientMap,entireCoefficientMap]
  congr 1 <;> congr 1 <;> abel

theorem ExpansionParameterInterval.uniform_named_coefficient_C1_remainder
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u,
      ∀ ρ ∈ Ioc 0 δ,
      1 < 1/ρ ∧ 1 < κ/ρ ∧
      DifferentiableAt ℝ (finiteCoefficientMap ρ κ) s ∧
      coefficientC1Remainder globalSolution (κ,s) ρ ≤ C*ρ^2 := by
  obtain ⟨δ,C,hδ,hC,hbound⟩ := hJ.uniform_moment_C1_remainder hk₀
  refine ⟨δ,C,hδ,hC,?_⟩
  intro κ hκ s hs ρ hρ
  obtain ⟨hp,hq,hf,hR⟩ := hbound κ hκ s hs ρ hρ
  have he := (entireMomentFamily_contDiffAt globalSolution (hJ.finite hs)
    (hk₀.trans_le hκ.1) 1).differentiableAt (by norm_num)
  refine ⟨hp,hq,hf.add (momentInitialOffset_differentiable s),?_⟩
  rw [coefficientC1Remainder_eq_moment globalSolution (κ,s) ρ hf he]
  exact hR

end RadialPower

#print axioms RadialPower.finiteCoefficientMap_eq_named
#print axioms RadialPower.ExpansionParameterInterval.uniform_named_coefficient_C1_remainder

