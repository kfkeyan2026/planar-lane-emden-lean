import LinearSmoothCompactLp
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.FiniteIntegral
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
namespace RadialPower.ProjectedLinear.SmoothLp

def sliceMass (f:ℝ×ℝ→ℝ) (x:ℝ) : ℝ:=∫y:ℝ,f (x,y)

theorem compactSmooth_coordinate_support (f:compactSmoothSubmodule (ℝ×ℝ)) :
    ∃R:ℝ,0 < R ∧ ∀z:ℝ×ℝ,z.1∉Icc (-R) R ∨ z.2∉Icc (-R) R → f.val z=0 := by
  obtain ⟨R,hR,hs⟩:=f.property.1.isCompact.isBounded.subset_closedBall_lt 0 (0:ℝ×ℝ)
  refine ⟨R,hR,?_⟩
  intro z hz
  apply image_eq_zero_of_notMem_tsupport
  intro hzs
  have hn:‖z‖ ≤ R:=by simpa only [mem_closedBall,dist_zero_right] using hs hzs
  have h1:‖z.1‖ ≤ R:=(norm_fst_le z).trans hn
  have h2:‖z.2‖ ≤ R:=(norm_snd_le z).trans hn
  have h1':z.1∈Icc (-R) R:=by simpa only [mem_Icc,Real.norm_eq_abs,abs_le] using h1
  have h2':z.2∈Icc (-R) R:=by simpa only [mem_Icc,Real.norm_eq_abs,abs_le] using h2
  exact hz.elim (fun h=>h h1') (fun h=>h h2')

theorem compactSmooth_slice_integrable (f:compactSmoothSubmodule (ℝ×ℝ)) (x:ℝ) :
    Integrable (fun y:ℝ=>f.val (x,y)) := by
  obtain ⟨R,_hR,hR⟩:=compactSmooth_coordinate_support f
  have hs:HasCompactSupport (fun y:ℝ=>f.val (x,y)):=
    HasCompactSupport.intro isCompact_Icc (fun y hy=>hR (x,y) (Or.inr hy))
  exact (f.property.2.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hs

/-- Integrating a genuine plane compact smooth datum in the Hilbert slice
coordinate gives a genuine compact smooth function of the other coordinate.
Smoothness is proved by a compact-domain parameter integral. -/
theorem compactSmooth_sliceMass (f:compactSmoothSubmodule (ℝ×ℝ)) :
    HasCompactSupport (sliceMass f.val) ∧ ContDiff ℝ ∞ (sliceMass f.val) := by
  obtain ⟨R,_hR,hR⟩:=compactSmooth_coordinate_support f
  let :IsFiniteMeasure (volume:Measure (Icc (-R) R)):=⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  have he (x:ℝ):sliceMass f.val x=∫y:Icc (-R) R,f.val (x,y):=by
    rw [integral_subtype measurableSet_Icc (fun y:ℝ=>f.val (x,y))]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy=>hR (x,y) (Or.inr hy))
  constructor
  · apply HasCompactSupport.intro isCompact_Icc
    intro x hx
    apply integral_eq_zero_of_ae
    exact ae_of_all _ (fun y=>hR (x,y) (Or.inl hx))
  · have hh:=DifferentialGeometry.Integral.Measure.contDiffOn_integral_subtype_of_isCompact
      (⊤:ℕ∞) isCompact_Icc (volume:Measure (Icc (-R) R))
      (U:=univ) (Ω:=univ) isOpen_univ isOpen_univ (by simp) f.property.2.contDiffOn
    apply contDiffOn_univ.mp
    apply hh.congr
    intro x _
    exact he x

def compactSmoothSliceMass (f:compactSmoothSubmodule (ℝ×ℝ)) : compactSmoothSubmodule ℝ :=
  ⟨sliceMass f.val,compactSmooth_sliceMass f⟩

/-- The actual tensor product remains smooth and compactly supported. -/
def compactSmoothTensor (f g:compactSmoothSubmodule ℝ) : compactSmoothSubmodule (ℝ×ℝ) := by
  refine ⟨fun z=>f.val z.1*g.val z.2,?_,
    (f.property.2.comp contDiff_fst).mul (g.property.2.comp contDiff_snd)⟩
  apply HasCompactSupport.intro (f.property.1.isCompact.prod g.property.1.isCompact)
  intro z hz
  by_cases hx:z.1∈tsupport f.val
  · have hy:z.2∉tsupport g.val:=fun hy=>hz ⟨hx,hy⟩
    rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]

end RadialPower.ProjectedLinear.SmoothLp
