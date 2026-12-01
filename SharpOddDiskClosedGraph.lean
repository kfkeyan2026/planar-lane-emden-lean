import SharpOddDiskLowerNorm
import SharpFlatNewtonClosedGraph

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder

theorem oddDiskHessian_isBoundedHolder {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hr : 0<r) (hrR : r<R)
    (f : FlatHolderData α S) :
    IsBoundedHolder α (fun x : flatHalfDisk r=>iteratedFDerivWithin ℝ 2
      (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} x) := by
  obtain ⟨C,hC⟩ := (oddDiskDirichletPotential_spec hα hα1 hR f).2.2.2.2.2.2 r hr hrR
  have hh := hC.holderWith
  change HolderWith C α (fun x : flatHalfDisk r=>iteratedFDerivWithin ℝ 2
    (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} x) at hh
  have hc := hh.continuous hα
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  apply ENNReal.add_ne_top.mpr
  constructor
  · apply ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    rw [eSupNormOn_le]
    intro x _
    exact ENNReal.ofReal_le_ofReal (hB x (mem_univ x))
  · exact ne_top_of_le_ne_top ENNReal.coe_ne_top hh.eHolderNorm_le

def oddDiskHessianLinear {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hr : 0<r) (hrR : r<R) :
    FlatHolderData α S →ₗ[ℝ]
      BoundedHolderSpace (X:=flatHalfDisk r)
        (F:=ContinuousMultilinearMap ℝ (fun _ : Fin 2=>ℂ) ℝ) α where
  toFun f := ⟨_,oddDiskHessian_isBoundedHolder hα hα1 hR hr hrR f⟩
  map_add' f g := by
    apply boundedHolderSpace_ext
    intro x
    exact congrArg (fun t=>t x) ((oddDiskJetLinear hα hα1 hR hrR 2 le_rfl).map_add f g)
  map_smul' a f := by
    apply boundedHolderSpace_ext
    intro x
    exact congrArg (fun t=>t x) ((oddDiskJetLinear hα hα1 hR hrR 2 le_rfl).map_smul a f)

private def diskJetExtension {r : ℝ} {F : Type*} [Zero F]
    (v : flatHalfDisk r → F) (x : ℂ) : F := by
  classical
  exact if hx : x∈flatHalfDisk r then v ⟨x,hx⟩ else 0

private theorem diskJetExtension_eq {r : ℝ} {F : Type*} [Zero F]
    (v : flatHalfDisk r → F) (x : flatHalfDisk r) : diskJetExtension v x=v x := by
  simp [diskJetExtension,x.2]

private theorem diskJetExtension_continuousOn {r : ℝ} {F : Type*}
    [Zero F] [TopologicalSpace F] {v : flatHalfDisk r → F} (hv : Continuous v) :
    ContinuousOn (diskJetExtension v) (flatHalfDisk r) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hv using 1
  funext x
  exact diskJetExtension_eq v x

/-- Closedness uses the genuine first derivatives of the SAME Dirichlet
solutions. The limiting Holder-valued Hessian is identified first in the
interior by differentiation of uniform limits and then at the diameter. -/
theorem oddDiskHessianLinear_seq_closed_graph {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hr : 0<r) (hrR : r<R)
    (fn : ℕ → FlatHolderData α S) (f : FlatHolderData α S)
    (H : BoundedHolderSpace (X:=flatHalfDisk r)
      (F:=ContinuousMultilinearMap ℝ (fun _ : Fin 2=>ℂ) ℝ) α)
    (hf : Tendsto fn atTop (𝓝 f))
    (hH : Tendsto (fun n=>oddDiskHessianLinear hα hα1 hR hr hrR (fn n)) atTop (𝓝 H)) :
    H=oddDiskHessianLinear hα hα1 hR hr hrR f := by
  let U : Set ℂ := {z | 0≤z.im}
  let J (g : FlatHolderData α S) := iteratedFDerivWithin ℝ 1 (oddDiskComplexPotential hα hα1 hR g) U
  let K (g : FlatHolderData α S) := iteratedFDerivWithin ℝ 2 (oddDiskComplexPotential hα hα1 hR g) U
  let Hext := diskJetExtension (fun x=>H x)
  let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2=>ℂ) ℝ
  have hfun : TendstoUniformlyOn (fun n=>K (fn n)) Hext atTop (flatHalfDisk r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hH) ε hε] with n hn
    intro x hx
    have he : Hext x=H ⟨x,hx⟩ := by simp [Hext,diskJetExtension,hx]
    rw [he,dist_comm,dist_eq_norm]
    have hb := norm_boundedHolderSpace_apply_le
      (oddDiskHessianLinear hα hα1 hR hr hrR (fn n)-H) ⟨x,hx⟩
    exact hb.trans_lt (by simpa only [dist_eq_norm] using hn)
  have hJ : TendstoUniformly
      (fun n x=>oddDiskFirstJetCLM hα hα1 hR hrR (fn n) x)
      (oddDiskFirstJetCLM hα hα1 hR hrR f) atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (((oddDiskFirstJetCLM hα hα1 hR hrR).continuous.tendsto f).comp hf)
  have hd (g : FlatHolderData α S) (x : ℂ) (hx : x∈interior (flatHalfDisk r)) :
      HasFDerivAt (J g) (curry (K g x)) x := by
    have hxS := interior_subset hx
    have hxR : x∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (hxS.1.trans_lt hrR)
    have hUn : U∈𝓝 x := mem_of_superset (mem_interior_iff_mem_nhds.mp hx)
      (show flatHalfDisk r ⊆ U from fun _ hy=>hy.2)
    have h := ((oddDiskComplexPotential_C2 hα hα1 hR g hxR hxS.2).iteratedFDerivWithin_right
      (i:=1) (m:=1) complex_upper_uniqueDiff (by norm_num) hxS.2).differentiableWithinAt
        (by norm_num)
    convert! h.hasFDerivWithinAt.hasFDerivAt hUn using 1
  have hEq : EqOn Hext (K f) (interior (flatHalfDisk r)) := by
    intro x hx
    have hu := curry.isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hfun.mono interior_subset)
    have hp (y : ℂ) (hy : y∈interior (flatHalfDisk r)) :
        Tendsto (fun n=>J (fn n) y) atTop (𝓝 (J f y)) := by
      exact hJ.tendsto_at ⟨y,interior_subset hy⟩
    have hD := hasFDerivAt_of_tendstoUniformlyOn isOpen_interior hu
      (fun n y hy=>hd (fn n) y hy) hp hx
    apply curry.injective
    exact hD.unique (hd f x hx)
  have hcH : ContinuousOn Hext (flatHalfDisk r) :=
    diskJetExtension_continuousOn ((boundedHolderSpace_holderWith H).continuous hα)
  have hcK : ContinuousOn (K f) (flatHalfDisk r) := by
    intro x hx
    have hxR : x∈ball (0:ℂ) R := mem_ball_zero_iff.mpr (hx.1.trans_lt hrR)
    exact ((oddDiskComplexPotential_C2 hα hα1 hR f hxR hx.2).continuousWithinAt_iteratedFDerivWithin
      complex_upper_uniqueDiff le_rfl hx.2).mono (fun _ hy=>hy.2)
  have he := hEq.of_subset_closure hcH hcK interior_subset
    (by rw [flatHalfDisk_closure_interior hr])
  apply boundedHolderSpace_ext
  intro x
  change H x=K f x
  simpa only [Hext,diskJetExtension_eq] using he x.2

def oddDiskHessianCLM {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hr : 0<r) (hrR : r<R) :
    FlatHolderData α S →L[ℝ]
      BoundedHolderSpace (X:=flatHalfDisk r)
        (F:=ContinuousMultilinearMap ℝ (fun _ : Fin 2=>ℂ) ℝ) α :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g:=oddDiskHessianLinear hα hα1 hR hr hrR)
    (fun fn f H hf hH=>oddDiskHessianLinear_seq_closed_graph hα hα1 hR hr hrR fn f H hf hH)

@[simp] theorem oddDiskHessianCLM_apply {α : ℝ≥0} {S R r : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (hr : 0<r) (hrR : r<R)
    (f : FlatHolderData α S) (x : flatHalfDisk r) :
    oddDiskHessianCLM hα hα1 hR hr hrR f x=
      iteratedFDerivWithin ℝ 2 (oddDiskComplexPotential hα hα1 hR f) {z : ℂ | 0≤z.im} x := rfl

end RadialPower.SharpSchauder
