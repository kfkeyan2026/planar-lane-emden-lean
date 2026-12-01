import FiniteExpansionArgumentDecayUniform
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set
open scoped ContDiff
namespace RadialPower.Residual

/-- The entire perturbation segment is inside the bounded-shift interval.
The estimate uses the actual derivative at every point of that interval. -/
theorem bounded_shift_difference {f:ℝ→ℝ} {b H D e:ℝ}
    (hH:0≤H) (hf:Differentiable ℝ f)
    (hD:∀x:ℝ,|x|≤H→|deriv f (b+x)|≤D) (he:|e|≤H) :
    |f (b+e)-f b|≤D*|e| := by
  have hseg (x:ℝ) (hx:x∈Icc (b-H) (b+H)) : |x-b|≤H := by
    apply abs_le.mpr
    constructor <;> linarith [hx.1,hx.2]
  have hd (x:ℝ) (hx:x∈Icc (b-H) (b+H)) : ‖deriv f x‖≤D := by
    simpa only [add_sub_cancel,Real.norm_eq_abs] using hD (x-b) (hseg x hx)
  have hb:b∈Icc (b-H) (b+H):=by constructor <;> linarith
  have hbe:b+e∈Icc (b-H) (b+H):=by
    constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2]
  simpa only [Real.norm_eq_abs,add_sub_cancel_left] using
    (convex_Icc (b-H) (b+H)).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>hf x) hd hb hbe

/-- True nonlinear increments of any fixed argument jet. All intermediate
arguments are covered by the proved bounded-shift source decay, including
segments crossing the positive-part threshold. -/
theorem uniform_source_perturbation {k₀ k₁ m l u H:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀)
    (hm:2 < m) (N:ℕ) (hH:0≤H) :
    ∃P C:ℝ,0<P ∧ 0<C ∧ ∀p κ s:ℝ,P≤p→κ∈Icc k₀ k₁→s∈Icc l u→
      1<p ∧ 1<κ*p ∧ ContDiff ℝ (N+1) (powerSource p) ∧
      ContDiff ℝ (N+1) (powerSource (κ*p)) ∧
      ∀a:PowerSolution p (κ*p) s,∀n≤N,∀r≥0,∀eV eU:ℝ,
        |eV|≤H→|eU|≤H→
        |iteratedDeriv n (powerSource p) (a.v r+eV)-iteratedDeriv n (powerSource p) (a.v r)|+
          |iteratedDeriv n (powerSource (κ*p)) (a.u r+eU)-iteratedDeriv n (powerSource (κ*p)) (a.u r)|≤
            C*(|eV|+|eU|)*(1+r)^(-m) := by
  obtain ⟨P,C,hP,hC,h⟩:=hJ.uniform_shifted_argument_decay hk₀ hm (N+1) hH
  refine ⟨P,C,hP,hC,?_⟩
  intro p κ s hp hκ hs
  obtain ⟨hp1,hq1,_hNp,_hNq,hfp,hfq,hdec⟩:=h p κ s hp hκ hs
  refine ⟨hp1,hq1,hfp,hfq,?_⟩
  intro a n hn r hr eV eU heV heU
  have hn':(n:ℕ∞ω)<((N+1:ℕ):ℕ∞ω):=by exact_mod_cast (show n<N+1 by omega)
  have hdfp:Differentiable ℝ (iteratedDeriv n (powerSource p)):=
    hfp.differentiable_iteratedDeriv n hn'
  have hdfq:Differentiable ℝ (iteratedDeriv n (powerSource (κ*p))):=
    hfq.differentiable_iteratedDeriv n hn'
  have hVp (x:ℝ) (hx:|x|≤H) :
      |deriv (iteratedDeriv n (powerSource p)) (a.v r+x)|≤C*(1+r)^(-m) := by
    rw [←iteratedDeriv_succ]
    have hd:=hdec a (n+1) (by omega) r hr x 0 hx (by simpa using hH)
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hd
  have hUq (x:ℝ) (hx:|x|≤H) :
      |deriv (iteratedDeriv n (powerSource (κ*p))) (a.u r+x)|≤C*(1+r)^(-m) := by
    rw [←iteratedDeriv_succ]
    have hd:=hdec a (n+1) (by omega) r hr 0 x (by simpa using hH) hx
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hd
  have hV:=bounded_shift_difference hH hdfp hVp heV
  have hU:=bounded_shift_difference hH hdfq hUq heU
  calc
    _≤(C*(1+r)^(-m))*|eV|+(C*(1+r)^(-m))*|eU|:=add_le_add hV hU
    _=_:=by ring

end RadialPower.Residual
