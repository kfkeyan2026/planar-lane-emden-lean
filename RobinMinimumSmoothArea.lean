import RobinMinimumCommutator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace PlanarPDE.RobinMinimum

/-- All properties here refer to the actual map and its actual inverse. -/
structure SmoothAreaProperties (T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop where
  preserves : MeasurePreserving T volume volume
  smooth : ContDiff ℝ ∞ T
  smooth_inv : ContDiff ℝ ∞ T.symm
  lipschitz : ∃C,LipschitzWith C T
  lipschitz_inv : ∃C,LipschitzWith C T.symm

theorem SmoothAreaProperties.trans {T S : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hT : SmoothAreaProperties T) (hS : SmoothAreaProperties S) :
    SmoothAreaProperties (T.trans S) := by
  obtain ⟨CT,hCT⟩ := hT.lipschitz
  obtain ⟨CS,hCS⟩ := hS.lipschitz
  obtain ⟨CiT,hCiT⟩ := hT.lipschitz_inv
  obtain ⟨CiS,hCiS⟩ := hS.lipschitz_inv
  exact ⟨hS.preserves.comp hT.preserves,hS.smooth.comp hT.smooth,
    hT.smooth_inv.comp hS.smooth_inv,⟨_,hCS.comp hCT⟩,⟨_,hCiT.comp hCiS⟩⟩

theorem SmoothAreaProperties.symm {T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hT : SmoothAreaProperties T) : SmoothAreaProperties T.symm :=
  ⟨MeasurePreserving.symm T.toMeasurableEquiv hT.preserves,hT.smooth_inv,
    hT.smooth,hT.lipschitz_inv,hT.lipschitz⟩

theorem smoothArea_shearCommutator {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    SmoothAreaProperties (shearCommutator f g hf.continuous hg.continuous) := by
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf (by simp)
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hgc hg (by simp)
  exact ⟨shearCommutator_measurePreserving _ _ _ _,(shearCommutator_contDiff hf hg).1,
    (shearCommutator_contDiff hf hg).2,(shearCommutator_lipschitz hK hL).1,
    (shearCommutator_lipschitz hK hL).2⟩

theorem smoothArea_swap : SmoothAreaProperties (Homeomorph.prodComm ℝ ℝ) := by
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume))
  have hd : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) :=
    contDiff_snd.prodMk contDiff_fst
  have hl := (LipschitzWith.prod_snd (α := ℝ) (β := ℝ)).prodMk LipschitzWith.prod_fst
  exact ⟨hmp,hd,hd,⟨_,hl⟩,⟨_,hl⟩⟩

end PlanarPDE.RobinMinimum
