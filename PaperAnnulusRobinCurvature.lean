import PaperAnnulusDiagonalSeries
import PaperRobinCompactMinima
import Mathlib.Analysis.Convex.Deriv

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric PlanarPDE
open scoped Topology
namespace PlanarArxiv.AnnularGreen
open PlanarPDE.AnnulusNonuniqueness PlanarPDE.NormalizedBoundary RadialPower.ProjectedLinear
local notation "E" => PlanarPDE.Plane

def positiveRay (b u:ℝ):E:=complexPlaneIsometry ((b*Real.exp u:ℝ):ℂ)

theorem positiveRay_norm {b:ℝ} (hb:0<b) (u:ℝ):‖positiveRay b u‖=b*Real.exp u:=by
  simp [positiveRay,abs_of_pos hb]

theorem positiveRay_mem {r b u:ℝ} (hr:0<r) (hrb:r<b) (hu:u∈Ioo (Real.log (r/b)) 0):
    positiveRay b u∈annulus r b:=by
  have hb:=hr.trans hrb
  have h₁:r/b<Real.exp u:=(Real.log_lt_iff_lt_exp (div_pos hr hb)).mp hu.1
  have h₂:Real.exp u<1:=Real.exp_lt_one_iff.mpr hu.2
  change r<‖positiveRay b u‖ ∧ ‖positiveRay b u‖<b
  rw [positiveRay_norm hb]
  exact ⟨by simpa [mul_comm] using (div_lt_iff₀ hb).mp h₁,by simpa using mul_lt_mul_of_pos_left h₂ hb⟩

def logRobin {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x) (u:ℝ):ℝ:=
  Perron.robinValue (annulusDomain r b hr hrb) hg (positiveRay b u)

theorem logRobin_formula {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    {u:ℝ} (hu:u∈Ioo (Real.log (r/b)) 0):
    logRobin hr hrb hg u=(-u^2/Real.log (r/b)+logRadialCorrection (r/b) u-Real.log b)/(2*Real.pi):=by
  have hb:=hr.trans hrb
  have hx:=positiveRay_mem hr hrb hu
  have he:‖complexPlaneIsometry.symm (positiveRay b u)‖=b*Real.exp u:=by
    rw [complexPlaneIsometry.symm.norm_map,positiveRay_norm hb]
  unfold logRobin
  rw [annulus_robin_formula hr hrb hg hx,annularRegular_diagonal hb (by rw [he];positivity),he,
    mul_div_cancel_left₀ _ hb.ne',Real.log_exp]

theorem logRobin_C2 {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    {u:ℝ} (hu:u∈Ioo (Real.log (r/b)) 0):ContDiffAt ℝ 2 (logRobin hr hrb hg) u:=by
  let D:=annulusDomain r b hr hrb
  have hx:=positiveRay_mem hr hrb hu
  have hR:=((Perron.robinValue_C2 D hg) _ hx).contDiffAt (D.isOpen.mem_nhds hx)
  have hray:ContDiff ℝ 2 (positiveRay b) := complexPlaneIsometry.toContinuousLinearEquiv.contDiff.comp
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul Real.contDiff_exp))
  exact hR.comp u hray.contDiffAt

/-- The logarithmic radius second derivative has a strictly positive
lower bound over the whole annulus. -/
theorem logRobin_second_derivative {r b:ℝ} (hr:0<r) (hrb:r<b)
    (hg:∀x∈frontier (annulus r b),C2GraphBoundaryAt (annulus r b) x)
    {u:ℝ} (hu:u∈Ioo (Real.log (r/b)) 0):
    -1/(Real.pi*Real.log (r/b)) ≤ deriv (deriv (logRobin hr hrb hg)) u := by
  let I:=Ioo (Real.log (r/b)) 0
  let f:=logRobin hr hrb hg
  let L:=Real.log (r/b)
  have hL:L<0:=Real.log_neg (div_pos hr (hr.trans hrb)) ((div_lt_one (hr.trans hrb)).mpr hrb)
  let G:=fun x:ℝ=>(2*Real.pi)*f x+Real.log b+x^2/L
  have hsame:EqOn (logRadialCorrection (r/b)) G I:=by
    intro x hx
    have he:=logRobin_formula hr hrb hg hx
    dsimp only [G,f,L]
    rw [he]
    field_simp
    ring
  have hcv:ConvexOn ℝ I G:=(logRadialCorrection_convex (div_pos hr (hr.trans hrb))
    ((div_lt_one (hr.trans hrb)).mpr hrb)).congr hsame
  have hf (x:ℝ) (hx:x∈I):ContDiffAt ℝ 2 f x:=logRobin_C2 hr hrb hg hx
  have hd (x:ℝ) (hx:x∈I):HasDerivAt G ((2*Real.pi)*deriv f x+2*x/L) x:=by
    have h₁:=((hf x hx).differentiableAt (by norm_num)).hasDerivAt.const_mul (2*Real.pi)
    exact (show HasDerivAt G ((2*Real.pi)*deriv f x+(2:ℕ)*x^(2-1)/L) x from
      (h₁.add_const (Real.log b)).fun_add ((hasDerivAt_pow 2 x).div_const L)) |>.congr_deriv (by norm_num)
  have hm:=hcv.monotoneOn_deriv (fun x hx=>(hd x hx).differentiableAt)
  have hnon:0≤deriv (deriv G) u:=by
    rw [←derivWithin_of_isOpen isOpen_Ioo hu]
    exact hm.derivWithin_nonneg
  have hloc:deriv G=ᶠ[𝓝 u](fun x=>(2*Real.pi)*deriv f x+2*x/L):=
    Filter.mem_of_superset (isOpen_Ioo.mem_nhds hu) (fun x hx=>(hd x hx).deriv)
  have hDI:ContDiffOn ℝ 1 (deriv f) I:=
    (show ContDiffOn ℝ 2 f I from fun x hx=>(hf x hx).contDiffWithinAt).deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hdf:DifferentiableAt ℝ (deriv f) u:=((hDI u hu).contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by norm_num)
  have hdd:HasDerivAt (fun x:ℝ=>(2*Real.pi)*deriv f x+2*x/L) ((2*Real.pi)*deriv (deriv f) u+2/L) u:=by
    have h₁:HasDerivAt (fun x:ℝ=>(2*Real.pi)*deriv f x) ((2*Real.pi)*deriv (deriv f) u) u:=
      hdf.hasDerivAt.const_mul _
    have h₂:HasDerivAt (fun x:ℝ=>2*x/L) (2/L) u:=by
      simpa only [mul_one,id_eq] using ((hasDerivAt_id u).const_mul 2).div_const L
    exact h₁.fun_add h₂
  rw [hloc.deriv_eq,hdd.deriv] at hnon
  change -1/(Real.pi*L)≤deriv (deriv f) u
  rw [div_le_iff_of_neg (mul_neg_of_pos_of_neg Real.pi_pos hL)]
  have hh:=mul_nonpos_of_nonneg_of_nonpos hnon hL.le
  field_simp [hL.ne] at hh
  linarith

end PlanarArxiv.AnnularGreen
