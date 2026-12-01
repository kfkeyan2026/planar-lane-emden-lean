import SharpFlatNewtonLowerNorm
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff NNReal
namespace RadialPower.SharpSchauder
open DifferentialGeometry.Analysis DifferentialGeometry.Analysis.Schauder

theorem flatHalfDisk_closure_interior {R : ℝ} (hR : 0<R) :
    closure (interior (flatHalfDisk R))=flatHalfDisk R := by
  have hv : Convex ℝ (flatHalfDisk R) := by
    have he : flatHalfDisk R=closedBall (0:ℂ) R ∩ {z : ℂ | 0≤z.im} := by
      ext z
      simp [flatHalfDisk,mem_closedBall,dist_zero_right]
    rw [he]
    exact (convex_closedBall (0:ℂ) R).inter (convex_halfSpace_im_ge 0)
  have hi : (interior (flatHalfDisk R)).Nonempty := by
    let z : ℂ := (R/2:ℝ)*Complex.I
    have hz : ‖z‖<R ∧ 0<z.im := by
      dsimp [z]
      simp only [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,
        Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.ofReal_im,
        Complex.I_re,zero_mul,add_zero]
      rw [Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<R/2)]
      constructor <;> linarith
    refine ⟨z,mem_interior_iff_mem_nhds.mpr ?_⟩
    apply mem_of_superset
      (((isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt continuous_const Complex.continuous_im)).mem_nhds hz)
    intro y hy
    exact ⟨hy.1.le,hy.2.le⟩
  rw [hv.closure_interior_eq_closure_of_nonempty_interior hi,
    (isCompact_flatHalfDisk R).isClosed.closure_eq]

private def halfDiskExtension {R : ℝ} {F : Type*} [Zero F]
    (v : flatHalfDisk R → F) (x : ℂ) : F := by
  classical
  exact if hx : x∈flatHalfDisk R then v ⟨x,hx⟩ else 0

private theorem halfDiskExtension_eq {R : ℝ} {F : Type*} [Zero F]
    (v : flatHalfDisk R → F) (x : flatHalfDisk R) : halfDiskExtension v x=v x := by
  simp [halfDiskExtension,x.2]

private theorem halfDiskExtension_continuousOn {R : ℝ} {F : Type*}
    [Zero F] [TopologicalSpace F] {v : flatHalfDisk R → F} (hv : Continuous v) :
    ContinuousOn (halfDiskExtension v) (flatHalfDisk R) := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert hv using 1
  funext x
  exact halfDiskExtension_eq v x

theorem flatNewtonHessianLinear_seq_closed_graph {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R)
    (fn : ℕ → FlatHolderData α S) (f : FlatHolderData α S)
    (H : BoundedHolderSpace (X:=flatHalfDisk R)
      (F:=ContinuousMultilinearMap ℝ (fun _ : Fin 2=>ℂ) ℝ) α)
    (hf : Tendsto fn atTop (𝓝 f))
    (hH : Tendsto (fun n=>flatNewtonHessianLinear hα hα1 hR (fn n)) atTop (𝓝 H)) :
    H=flatNewtonHessianLinear hα hα1 hR f := by
  let U : Set ℂ := {z | 0≤z.im}
  let J (g : FlatHolderData α S) := iteratedFDerivWithin ℝ 1 (flatNewtonPotential g) U
  let K (g : FlatHolderData α S) := iteratedFDerivWithin ℝ 2 (flatNewtonPotential g) U
  let Hext := halfDiskExtension (fun x=>H x)
  let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2=>ℂ) ℝ
  have hfun : TendstoUniformlyOn (fun n=>K (fn n)) Hext atTop (flatHalfDisk R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hH) ε hε] with n hn
    intro x hx
    have he : Hext x=H ⟨x,hx⟩ := by simp [Hext,halfDiskExtension,hx]
    rw [he,dist_comm,dist_eq_norm]
    have hb := norm_boundedHolderSpace_apply_le
      (flatNewtonHessianLinear hα hα1 hR (fn n)-H) ⟨x,hx⟩
    exact hb.trans_lt (by simpa only [dist_eq_norm] using hn)
  have hJ : TendstoUniformly
      (fun n x=>flatNewtonFirstJetCLM hα hα1 R (fn n) x)
      (flatNewtonFirstJetCLM hα hα1 R f) atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp
      (((flatNewtonFirstJetCLM hα hα1 R).continuous.tendsto f).comp hf)
  have hd (g : FlatHolderData α S) (x : ℂ) (hx : x∈interior (flatHalfDisk R)) :
      HasFDerivAt (J g) (curry (K g x)) x := by
    have hxS := interior_subset hx
    have hUn : U∈𝓝 x := mem_of_superset (mem_interior_iff_mem_nhds.mp hx)
      (show flatHalfDisk R ⊆ U from fun _ hy=>hy.2)
    have h := (flatNewtonPotential_contDiffOn hα hα1 g).differentiableOn_iteratedFDerivWithin
      (m:=1) (by norm_num) complex_upper_uniqueDiff x hxS.2
    convert! h.hasFDerivWithinAt.hasFDerivAt hUn using 1
  have hEq : EqOn Hext (K f) (interior (flatHalfDisk R)) := by
    intro x hx
    have hu := curry.isometry.uniformContinuous.comp_tendstoUniformlyOn
      (hfun.mono interior_subset)
    have hp (y : ℂ) (hy : y∈interior (flatHalfDisk R)) :
        Tendsto (fun n=>J (fn n) y) atTop (𝓝 (J f y)) := by
      exact hJ.tendsto_at ⟨y,interior_subset hy⟩
    have hD := hasFDerivAt_of_tendstoUniformlyOn isOpen_interior hu
      (fun n y hy=>hd (fn n) y hy) hp hx
    apply curry.injective
    exact hD.unique (hd f x hx)
  have hcH : ContinuousOn Hext (flatHalfDisk R) :=
    halfDiskExtension_continuousOn ((boundedHolderSpace_holderWith H).continuous hα)
  have hcK : ContinuousOn (K f) (flatHalfDisk R) :=
    ((flatNewtonPotential_contDiffOn hα hα1 f).continuousOn_iteratedFDerivWithin
      (m:=2) le_rfl complex_upper_uniqueDiff).mono (fun _ hx=>hx.2)
  have he := hEq.of_subset_closure hcH hcK interior_subset
    (by rw [flatHalfDisk_closure_interior hR])
  apply boundedHolderSpace_ext
  intro x
  change H x=K f x
  simpa only [Hext,halfDiskExtension_eq] using he x.2

/-- The genuine Holder Hessian operator is bounded by the closed graph theorem.
Its closedness was derived from actual first-derivative convergence and the
native derivative-limit theorem, including continuity at the flat boundary. -/
def flatNewtonHessianCLM {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) :
    FlatHolderData α S →L[ℝ]
      BoundedHolderSpace (X:=flatHalfDisk R)
        (F:=ContinuousMultilinearMap ℝ (fun _ : Fin 2=>ℂ) ℝ) α :=
  ContinuousLinearMap.ofSeqClosedGraph
    (g:=flatNewtonHessianLinear hα hα1 hR)
    (fun fn f H hf hH=>flatNewtonHessianLinear_seq_closed_graph hα hα1 hR fn f H hf hH)

@[simp] theorem flatNewtonHessianCLM_apply {α : ℝ≥0} {S R : ℝ}
    (hα : 0<α) (hα1 : α<1) (hR : 0<R) (f : FlatHolderData α S) (x : flatHalfDisk R) :
    flatNewtonHessianCLM hα hα1 hR f x=
      iteratedFDerivWithin ℝ 2 (flatNewtonPotential f) {z : ℂ | 0≤z.im} x := rfl

end RadialPower.SharpSchauder
