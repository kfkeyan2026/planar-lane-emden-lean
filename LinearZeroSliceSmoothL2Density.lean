import LinearZeroMeanSmoothL2Density
import LinearPlaneSliceMass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff ENNReal
namespace RadialPower.ProjectedLinear.SmoothLp

local notation "μP" => Measure.prod (volume:Measure ℝ) (volume:Measure ℝ)

theorem compactSmoothToPlaneL2_norm_sq (f:compactSmoothSubmodule (ℝ×ℝ)) :
    ‖compactSmoothToLp μP 2 f‖^2=∫x,f.val x*f.val x ∂μP := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [compactSmoothToLp_coeFn μP 2 f] with x hx
  simp only [hx]
  rfl

/-- The norm of the actual compact smooth tensor product is the product
of the actual L2 norms, using the genuine product measure integral. -/
theorem compactSmoothTensor_L2_norm (f g:compactSmoothSubmodule ℝ) :
    ‖compactSmoothToLp μP 2 (compactSmoothTensor f g)‖=
      ‖compactSmoothToLp volume 2 f‖*‖compactSmoothToLp volume 2 g‖ := by
  have hs:‖compactSmoothToLp μP 2 (compactSmoothTensor f g)‖^2=
      ‖compactSmoothToLp volume 2 f‖^2*‖compactSmoothToLp volume 2 g‖^2:=by
    rw [compactSmoothToPlaneL2_norm_sq,compactSmoothToL2_norm_sq,compactSmoothToL2_norm_sq]
    calc
      _ = ∫z:ℝ×ℝ,(f.val z.1*f.val z.1)*(g.val z.2*g.val z.2) ∂μP:=by
        apply integral_congr_ae
        filter_upwards [] with z
        change (f.val z.1*g.val z.2)*(f.val z.1*g.val z.2)=_
        ring
      _ = _:=integral_prod_mul (fun x:ℝ=>f.val x*f.val x) (fun y:ℝ=>g.val y*g.val y)
  have h0:=norm_nonneg (compactSmoothToLp μP 2 (compactSmoothTensor f g))
  have h1:=mul_nonneg (norm_nonneg (compactSmoothToLp volume 2 f))
    (norm_nonneg (compactSmoothToLp volume 2 g))
  nlinarith only [hs,h0,h1]

def zeroSliceSmoothSubmodule : Submodule ℝ (compactSmoothSubmodule (ℝ×ℝ)) where
  carrier:={f | ∀x:ℝ,sliceMass f.val x=0}
  zero_mem':=by intro x; simp [sliceMass]
  add_mem':=by
    intro f g hf hg x
    change (∫y:ℝ,f.val (x,y)+g.val (x,y))=0
    rw [integral_add (compactSmooth_slice_integrable f x) (compactSmooth_slice_integrable g x)]
    change sliceMass f.val x+sliceMass g.val x=0
    rw [hf x,hg x,zero_add]
  smul_mem':=by
    intro a f hf x
    change (∫y:ℝ,a*f.val (x,y))=0
    rw [integral_const_mul]
    change a*sliceMass f.val x=0
    rw [hf x,mul_zero]

def zeroSliceSmoothToL2 : zeroSliceSmoothSubmodule →ₗ[ℝ] Lp ℝ 2 μP :=
  (compactSmoothToLp μP 2).comp zeroSliceSmoothSubmodule.subtype

/-- Compact smooth plane functions whose integral vanishes on every
vertical slice are truly dense in plane L2. Each smooth approximant is
corrected by its genuine compact smooth slice mass times a broad unit-mass
bump. The correction's L2 norm is computed, not assumed small. -/
theorem zeroSliceSmoothToL2_denseRange : DenseRange zeroSliceSmoothToL2 := by
  apply Metric.denseRange_iff.mpr
  intro f ε hε
  obtain ⟨g,hg⟩:=Metric.denseRange_iff.mp
    (compactSmoothToLp_denseRange μP 2 (by norm_num)) f (ε/2) (by positivity)
  let m:=compactSmoothSliceMass g
  let A:=‖compactSmoothToLp volume 2 m‖
  have hA:0 ≤ A:=norm_nonneg _
  obtain ⟨b,hb,hbn⟩:=exists_unitMass_compactSmooth_small_L2
    (ε:=ε/(2*(A+1))) (by positivity)
  let z:compactSmoothSubmodule (ℝ×ℝ):=g-compactSmoothTensor m b
  have hz:z∈zeroSliceSmoothSubmodule:=by
    intro x
    change (∫y:ℝ,g.val (x,y)-m.val x*b.val y)=0
    rw [integral_sub (compactSmooth_slice_integrable g x)
      ((compactSmooth_integrable b).const_mul (m.val x)),integral_const_mul,hb,mul_one]
    change sliceMass g.val x-sliceMass g.val x=0
    exact sub_self _
  refine ⟨⟨z,hz⟩,?_⟩
  have he:zeroSliceSmoothToL2 ⟨z,hz⟩=
      compactSmoothToLp μP 2 g-compactSmoothToLp μP 2 (compactSmoothTensor m b):=by
    change compactSmoothToLp μP 2 (g-compactSmoothTensor m b)=_
    rw [map_sub]
  have hn:‖compactSmoothToLp μP 2 (compactSmoothTensor m b)‖ ≤ ε/2:=by
    rw [compactSmoothTensor_L2_norm]
    change A*‖compactSmoothToLp volume 2 b‖ ≤ ε/2
    have hh:=mul_le_mul_of_nonneg_left hbn.le hA
    have hi:0 < A+1:=by positivity
    have heps:A*(ε/(2*(A+1))) ≤ ε/2:=by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      have heq:(A*(ε/(2*(A+1))))*2=ε*A/(A+1):=by field_simp
      rw [heq]
      apply (div_le_iff₀ hi).mpr
      nlinarith only [hε]
    exact hh.trans heps
  have hdist:dist (compactSmoothToLp μP 2 g) (zeroSliceSmoothToL2 ⟨z,hz⟩) ≤ ε/2:=by
    rw [he,dist_eq_norm,sub_sub_cancel]
    exact hn
  exact (dist_triangle f (compactSmoothToLp μP 2 g) _).trans_lt (by linarith)

end RadialPower.ProjectedLinear.SmoothLp
