import TransportCompactTwoJetTaylor
import TransportAffineJetContinuity

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineAmplitudeFamily (f:E→ℝ) (z:(ℝ×(ℝ×E))×E) : ℝ :=
  z.1.1*f (z.1.2.1 • z.2+z.1.2.2)

theorem affineAmplitudeFamily_contDiff (f:E→ℝ) (hf:ContDiff ℝ 3 f) :
    ContDiff ℝ 3 (affineAmplitudeFamily f) :=
  contDiff_fst.fst.mul (hf.comp
    ((contDiff_fst.snd.fst.smul contDiff_snd).add contDiff_fst.snd.snd))

theorem affineAmplitudeFamily_direction (f:E→ℝ) (hf:ContDiff ℝ 3 f)
    (a':ℝ) (q':ℝ×E) (y:E) :
    fderiv ℝ (fun c=>affineAmplitudeFamily f (c,y)) (1,(1,0)) (a',q') =
      a'*f y+fderiv ℝ f y (q'.1 • y+q'.2) := by
  let γ : ℝ→ℝ×(ℝ×E) := fun t=>(1+t*a',(1+t*q'.1,t • q'.2))
  have hγ : HasDerivAt γ (a',q') 0 := by
    convert! (((hasDerivAt_id (0:ℝ)).mul_const a').const_add 1).prodMk
      ((((hasDerivAt_id (0:ℝ)).mul_const q'.1).const_add 1).prodMk
        ((hasDerivAt_id (0:ℝ)).smul_const q'.2)) using 1; simp
  have hg0 : γ 0=(1,(1,0)) := by simp [γ]
  have hparam : DifferentiableAt ℝ (fun c=>affineAmplitudeFamily f (c,y)) (1,(1,0)) :=
    ((affineAmplitudeFamily_contDiff f hf).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) _
  have hp : HasFDerivAt (fun c=>affineAmplitudeFamily f (c,y))
      (fderiv ℝ (fun c=>affineAmplitudeFamily f (c,y)) (1,(1,0))) (γ 0) := by
    simpa only [hg0] using hparam.hasFDerivAt
  have hchain := hp.comp_hasDerivAt (0:ℝ) hγ
  have hi : HasDerivAt (fun t:ℝ=>(1+t*q'.1) • y+t • q'.2)
      (q'.1 • y+q'.2) 0 := by
    convert! ((((hasDerivAt_id (0:ℝ)).mul_const q'.1).const_add 1).smul_const y).add
      ((hasDerivAt_id (0:ℝ)).smul_const q'.2) using 1; simp
  have hp' : HasFDerivAt f (fderiv ℝ f y) ((1+(0:ℝ)*q'.1) • y+(0:ℝ) • q'.2) := by
    simpa only [zero_mul,add_zero,one_smul,zero_smul] using
      (hf.differentiable (by norm_num) y).hasFDerivAt
  have hfchain := hp'.comp_hasDerivAt (0:ℝ) hi
  have hmul := (((hasDerivAt_id (0:ℝ)).mul_const a').const_add 1).mul hfchain
  have he := hchain.unique hmul
  simpa [γ,affineAmplitudeFamily] using he

theorem smooth_affine_two_jet_taylor [FiniteDimensional ℝ E] (f:E→ℝ) (hf:ContDiff ℝ 3 f)
    (a:ℝ→ℝ) (q:ℝ→ℝ×E) (a':ℝ) (q':ℝ×E)
    (ha0:a 0=1) (hq0:q 0=(1,0))
    (ha:HasDerivAt a a' 0) (hq:HasDerivAt q q' 0) :
    ∀ K:Set E,IsCompact K→∀ ε:ℝ,0<ε→∀ᶠ t in 𝓝 (0:ℝ),∀ x∈K,∀ n:ℕ,n≤2→
      ‖iteratedFDeriv ℝ n (fun y=>a t*f ((q t).1 • y+(q t).2)-f y-
        t*(a'*f y+fderiv ℝ f y (q'.1 • y+q'.2))) x‖≤ε*|t| := by
  intro K hK ε hε
  have h := compact_two_jet_curve_taylor hK (affineAmplitudeFamily f)
    (affineAmplitudeFamily_contDiff f hf) (fun t=>(a t,q t)) (a',q')
    (ha.prodMk hq) ε hε
  simp only [ha0,hq0] at h
  simp_rw [affineAmplitudeFamily_direction f hf] at h
  simpa only [affineAmplitudeFamily,one_smul,add_zero,one_mul,smul_eq_mul] using h

end RadialPower.Transport

