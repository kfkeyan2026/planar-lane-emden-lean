import RobinMinimumShears

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
namespace PlanarPDE.RobinMinimum

/-- The commutator of two actual area-preserving shears. -/
def shearCommutator (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (((verticalShear g hg).symm.trans (horizontalShear f hf).symm).trans
    (verticalShear g hg)).trans (horizontalShear f hf)

theorem shearCommutator_apply (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (z : ℝ × ℝ) :
    shearCommutator f g hf hg z =
      (z.1-f (z.2-g z.1)+f (z.2-g z.1+g (z.1-f (z.2-g z.1))),
       z.2-g z.1+g (z.1-f (z.2-g z.1))) := rfl

theorem shearCommutator_measurePreserving (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    MeasurePreserving (shearCommutator f g hf hg) volume volume :=
  (horizontalShear_measurePreserving f hf).comp
    ((verticalShear_measurePreserving g hg).comp
      ((horizontalShear_symm_measurePreserving f hf).comp
        (verticalShear_symm_measurePreserving g hg)))

theorem shearCommutator_contDiff {f g : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (shearCommutator f g hf.continuous hg.continuous) ∧
      ContDiff ℝ ∞ (shearCommutator f g hf.continuous hg.continuous).symm := by
  obtain ⟨hH,hHi⟩ := horizontalShear_contDiff hf
  obtain ⟨hV,hVi⟩ := verticalShear_contDiff hg
  exact ⟨hH.comp (hV.comp (hHi.comp hVi)),hV.comp (hH.comp (hVi.comp hHi))⟩

theorem shearCommutator_lipschitz {f g : ℝ → ℝ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g) :
    (∃ C, LipschitzWith C (shearCommutator f g hf.continuous hg.continuous)) ∧
    (∃ C, LipschitzWith C (shearCommutator f g hf.continuous hg.continuous).symm) := by
  obtain ⟨⟨C,hH⟩,⟨Ci,hHi⟩⟩ := horizontalShear_lipschitz hf
  obtain ⟨⟨D,hV⟩,⟨Di,hVi⟩⟩ := verticalShear_lipschitz hg
  exact ⟨⟨_,hH.comp (hV.comp (hHi.comp hVi))⟩,
    ⟨_,hV.comp (hH.comp (hVi.comp hHi))⟩⟩

theorem shearCommutator_eq_translation {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {z : ℝ × ℝ} {d e : ℝ}
    (hfy : f z.2 = d) (hgx : g z.1 = e) (hfshift : f (z.2-e) = 0) :
    shearCommutator f g hf hg z = z+(d,0) := by
  rw [shearCommutator_apply,hgx,hfshift]
  simp only [sub_zero,hgx,sub_add_cancel,hfy]
  ext <;> simp

/-- Outside a bounded rectangle the two strip-supported shears cancel exactly. -/
theorem shearCommutator_eq_self {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) {rF rG BF BG : ℝ}
    (hf0 : ∀y,rF ≤ |y| → f y = 0) (hg0 : ∀x,rG ≤ |x| → g x = 0)
    (hfB : ∀y,|f y| ≤ BF) (hgB : ∀x,|g x| ≤ BG)
    {z : ℝ × ℝ} (hz : rG+BF ≤ |z.1| ∨ rF+BG ≤ |z.2|) :
    shearCommutator f g hf hg z = z := by
  have hBF : 0 ≤ BF := (abs_nonneg (f 0)).trans (hfB 0)
  have hBG : 0 ≤ BG := (abs_nonneg (g 0)).trans (hgB 0)
  rcases hz with hx | hy
  · have hgx : g z.1 = 0 := hg0 _ (by linarith)
    have hgs : g (z.1-f z.2) = 0 := hg0 _ (by
      have ht := abs_sub_abs_le_abs_sub z.1 (f z.2)
      have hb := hfB z.2
      linarith)
    rw [shearCommutator_apply,hgx]
    simp only [sub_zero,hgs,add_zero,sub_add_cancel,Prod.mk.eta]
  · have hfy : f z.2 = 0 := hf0 _ (by linarith)
    have hfs : f (z.2-g z.1) = 0 := hf0 _ (by
      have ht := abs_sub_abs_le_abs_sub z.2 (g z.1)
      have hb := hgB z.1
      linarith)
    rw [shearCommutator_apply,hfs]
    simp only [sub_zero,sub_add_cancel,hfy,add_zero,Prod.mk.eta]

end PlanarPDE.RobinMinimum
