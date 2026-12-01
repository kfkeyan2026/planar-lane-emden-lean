import LinearClassicalOuterControl
import LinearShrinkingCoreZero

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology
namespace PlanarArxiv.MorseSphere
open RadialPower LinearBarrier
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuinely positive exterior barrier continues to work for every
spectral parameter in [0,1]. The correction error is explicitly absorbed. -/
theorem spectral_barrier_perturbation {a A B W L c U t lam:ℝ}
    (ha:0≤a) (hW:0≤W) (hB:0≤B) (hBU:B≤U) (ht:0≤t)
    (hlam:lam≤1) (hmajor:2*a≤A+t*W)
    (hbase:c*W≤L-A*B) (hsmall:t*U≤c/2) :
    (c/2)*W≤L-(lam*a+lam*a)*B := by
  have h1:lam*a+lam*a≤2*a:=by nlinarith
  have h2:(lam*a+lam*a)*B≤(A+t*W)*B:=
    mul_le_mul_of_nonneg_right (h1.trans hmajor) hB
  have h3:t*W*B≤(c/2)*W:=by
    calc
      _≤t*W*U:=mul_le_mul_of_nonneg_left hBU (mul_nonneg ht hW)
      _=(t*U)*W:=by ring
      _≤(c/2)*W:=mul_le_mul_of_nonneg_right hsmall hW
  nlinarith

/-- Sup-normalization cannot escape all cores when an actual exterior
barrier is available. The result concerns an actual value on a physical
core ball, not a presumed nonzero blow-up limit. -/
theorem scalar_spectral_core_capture {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    {u V w:E→ℝ} {lam σ R U c:ℝ}
    (hu:ContinuousOn u (closure Ω)) (hu2:∀x∈Ω,ContDiffAt ℝ 2 u x)
    (hz:∀x∈frontier Ω,u x=0) (hV:∀x∈Ω,0≤V x)
    (hlam:0≤lam) (hPDE:∀x∈Ω,-Laplacian.laplacian u x=lam*V x*u x)
    (hw:ContinuousOn w (closure Ω)) (hR:0<R) (hU:0≤U) (hc:0<c)
    {δ:Fin N→ℝ} (hδ:∀i,0<δ i) (ξ:Fin N→E)
    (hbar:∀x∈exteriorDomain Ω R δ ξ,
      ContDiffAt ℝ 2 (barrier w σ R δ ξ) x ∧
      1≤barrier w σ R δ ξ x ∧barrier w σ R δ ξ x≤U ∧
      c*Residual.residualWeight σ δ ξ x≤-Laplacian.laplacian (barrier w σ R δ ξ) x-
        (lam*V x+lam*V x)*barrier w σ R δ ξ x)
    (hpeak:∃x∈Ω,|u x|=1) :
    ∃i:Fin N,∃x∈closure Ω,x∈closedBall (ξ i) (R*δ i) ∧
      1/(4*(1+U))≤|u x| := by
  by_contra hn
  push Not at hn
  have hC:0<1/(4*(1+U)):=by positivity
  have hcore (i:Fin N) (x:E) (hx:x∈closure Ω) (hi:x∈closedBall (ξ i) (R*δ i)):
      |u x|+|u x|≤2*(1/(4*(1+U))):=by
    have hh:=hn i x hx hi
    linarith
  have hcontrol:=classical_outer_control (f:=fun _=>0) (g:=fun _=>0) hΩ hb hu hu hu2 hu2
    (fun x hx=>⟨hz x hx,hz x hx⟩) hw hR hU hc (H:=0) (by norm_num)
    (M:=2*(1/(4*(1+U)))) (by positivity) hδ ξ
    (fun x hx=>mul_nonneg hlam (hV x hx)) (fun x hx=>mul_nonneg hlam (hV x hx))
    (fun x hx=>by simpa only [add_zero] using hPDE x hx)
    (fun x hx=>by simpa only [add_zero] using hPDE x hx)
    (fun _ _=>by simp) hcore hbar
  obtain ⟨x,hx,hpx⟩:=hpeak
  have hh:=hcontrol x hx
  rw [hpx] at hh
  have hval:(1+U)*(2*(1/(4*(1+U)))+0/c)=1/2:=by
    field_simp
    ring
  rw [hval] at hh
  norm_num at hh

end PlanarArxiv.MorseSphere
