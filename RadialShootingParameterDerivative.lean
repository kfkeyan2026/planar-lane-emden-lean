import RadialShootingParameterEstimates
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

lemma linearization_source_bound {u₀ v₀ u₁ v₁ A P Q h : ℝ}
    (hu₀ : u₀ ≤ A) (hu₁ : u₁ ≤ A) (hv₀ : v₀ ≤ 0) (hv₁ : v₁ ≤ 0) :
    |(-Real.exp v₁ - -Real.exp v₀)-h*(Real.exp v₀*Q)|+
      |(-Real.exp u₀ - -Real.exp u₁)-h*(Real.exp u₀*P)| ≤
      (1+Real.exp A)*(|u₁-u₀-h*P|+|v₀-v₁-h*Q|)+
        Real.exp A*|u₁-u₀|^2+|v₁-v₀|^2 := by
  have hu := exp_remainder_bound hu₀ hu₁
  have hv := exp_remainder_bound hv₀ hv₁
  rw [Real.exp_zero, one_mul] at hv
  have hU : Real.exp u₀ ≤ Real.exp A := Real.exp_le_exp.mpr hu₀
  have hV : Real.exp v₀ ≤ 1 := by simpa using Real.exp_le_exp.mpr hv₀
  have hdu : |(-Real.exp v₁ - -Real.exp v₀)-h*(Real.exp v₀*Q)| ≤
      Real.exp v₀*|v₀-v₁-h*Q|+|v₁-v₀|^2 := by
    have he : (-Real.exp v₁ - -Real.exp v₀)-h*(Real.exp v₀*Q) =
        Real.exp v₀*(v₀-v₁-h*Q)-
          (Real.exp v₁-Real.exp v₀-Real.exp v₀*(v₁-v₀)) := by ring
    rw [he]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact add_le_add_right hv _
  have hdv : |(-Real.exp u₀ - -Real.exp u₁)-h*(Real.exp u₀*P)| ≤
      Real.exp u₀*|u₁-u₀-h*P|+Real.exp A*|u₁-u₀|^2 := by
    have he : (-Real.exp u₀ - -Real.exp u₁)-h*(Real.exp u₀*P) =
        Real.exp u₀*(u₁-u₀-h*P)+
          (Real.exp u₁-Real.exp u₀-Real.exp u₀*(u₁-u₀)) := by ring
    rw [he]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact add_le_add_right hu _
  have hbU := mul_le_mul_of_nonneg_right hU (abs_nonneg (u₁-u₀-h*P))
  have hbV := mul_le_mul_of_nonneg_right hV (abs_nonneg (v₀-v₁-h*Q))
  nlinarith [abs_nonneg (u₁-u₀-h*P),
    mul_nonneg (Real.exp_pos A).le (abs_nonneg (v₀-v₁-h*Q))]

/-- The actual nonlinear shooting difference minus an actual linearized
solution is quadratic in the initial displacement on every finite interval.
Neither parameter derivatives nor a difference-quotient limit are hypotheses. -/
theorem linearization_quadratic_error {s h R : ℝ} (base : Solution s)
    (other : Solution (s+h)) (L : LinearizedSolution base)
    (hh : |h| ≤ 1) (hR : 0 ≤ R) :
    |other.u R-base.u R-h*L.P R|+|base.v R-other.v R-h*L.Q R| ≤
      (R^2*(1+Real.exp (s+1))*Real.exp ((1+Real.exp (s+1))*R^2)^2*
        Real.exp ((1+Real.exp (s+1))*R^2))*h^2 := by
  let A := s+1
  let C := 1+Real.exp A
  let K := Real.exp (C*R^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hs : s ≤ A := by dsimp [A]; linarith
  have hsh : s+h ≤ A := by dsimp [A]; linarith [le_abs_self h]
  have hb := base.decrease_and_tendsto
  have ho := other.decrease_and_tendsto
  have hD := (other.equation_u.sub base.equation_u).sub (L.equation_P.const_mul h)
  have hE := (base.equation_v.sub other.equation_v).sub (L.equation_Q.const_mul h)
  have hhbound (t : ℝ) (ht : t ∈ Icc 0 R) :
      |other.u t-base.u t|+|base.v t-other.v t| ≤ |h| * K := by
    have hl := solution_lipschitz base other hs hsh ht.1
    have ht2 : t^2 ≤ R^2 := by nlinarith [ht.1, ht.2]
    have he : Real.exp (C*t^2) ≤ K := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht2 hC)
    have hem := mul_le_mul_of_nonneg_left he (abs_nonneg h)
    simp only [add_sub_cancel_left, abs_sub_comm (other.v t)] at hl
    exact hl.trans hem
  have hsource (t : ℝ) (ht : t ∈ Icc 0 R) :
      |((-Real.exp (other.v t))-(-Real.exp (base.v t)))-h*(Real.exp (base.v t)*L.Q t)|+
      |((-Real.exp (base.u t))-(-Real.exp (other.u t)))-h*(Real.exp (base.u t)*L.P t)| ≤
      C*(|other.u t-base.u t-h*L.P t|+|base.v t-other.v t-h*L.Q t|)+C*K^2*h^2 := by
    have hlin := linearization_source_bound (P := L.P t) (Q := L.Q t) (h := h)
      ((hb.2.2.1 t ht.1).1.trans hs) ((ho.2.2.1 t ht.1).1.trans hsh)
      (hb.2.2.1 t ht.1).2 (ho.2.2.1 t ht.1).2
    have hdif := hhbound t ht
    have hdu : |other.u t-base.u t| ≤ |h| * K := by linarith [abs_nonneg (base.v t-other.v t)]
    have hdv : |other.v t-base.v t| ≤ |h| * K := by
      rw [abs_sub_comm]
      linarith [abs_nonneg (other.u t-base.u t)]
    have hdu2 := pow_le_pow_left₀ (abs_nonneg _) hdu 2
    have hdv2 := pow_le_pow_left₀ (abs_nonneg _) hdv 2
    have habsq : (|h| * K)^2 = K^2*h^2 := by rw [mul_pow, sq_abs]; ring
    rw [habsq] at hdu2 hdv2
    have hduE := mul_le_mul_of_nonneg_left hdu2 (Real.exp_pos A).le
    dsimp [C] at *
    nlinarith
  have hmain := pair_forcing_bound hD hE (C := C) (H := C*K^2*h^2)
    hC (by positivity) hR hsource
  simp only [other.initial_u, base.initial_u, base.initial_v, other.initial_v,
    L.initial_P, L.initial_Q, mul_one, mul_zero, sub_self, abs_zero, zero_add,
    add_sub_cancel_left] at hmain
  convert! hmain using 1
  dsimp [C,K,A]
  ring

lemma hasDerivAt_of_quadratic_remainder {F : ℝ → ℝ} {s P C : ℝ}
    (hbound : ∀ h : ℝ, |h| ≤ 1 → |F (s+h)-F s-h*P| ≤ C*h^2) :
    HasDerivAt F P s := by
  have hlim : Tendsto (fun h : ℝ => C*|h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (continuous_abs.tendsto (0:ℝ))).mono_left
      nhdsWithin_le_nhds
  have hb : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ‖h⁻¹*(F (s+h)-F s)-P‖ ≤ C*|h| := by
    have hnb : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ∈ Ioo (-1) 1 :=
      (show ∀ᶠ h : ℝ in 𝓝 0, h ∈ Ioo (-1) 1 from
        Ioo_mem_nhds (by norm_num) (by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hnb] with h hn hsmall
    have hn' : h ≠ 0 := by simpa using hn
    have hhp : 0 < |h| := abs_pos.mpr hn'
    have hh : |h| ≤ 1 := abs_le.mpr ⟨hsmall.1.le,hsmall.2.le⟩
    rw [Real.norm_eq_abs]
    have he : h⁻¹*(F (s+h)-F s)-P = (F (s+h)-F s-h*P)/h := by
      field_simp
    rw [he, abs_div]
    apply (div_le_iff₀ hhp).mpr
    calc
      _ ≤ C*h^2 := hbound h hh
      _ = C * |h| * |h| := by rw [mul_assoc, ← sq, sq_abs]
  have hzero : Tendsto (fun h : ℝ => h⁻¹*(F (s+h)-F s)-P) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hb hlim)
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [sub_add_cancel, zero_add, smul_eq_mul] using hzero.add_const P

/-- For any family of actual nonlinear solutions, an actual regular solution
of the linearized equation is its parameter derivative. Parameter
differentiability is proved, not supplied as a field or hypothesis.

Existence of the nonlinear family and of L are explicit inputs. This theorem
does not claim to construct either one. -/
theorem parameter_derivative_identification (family : ∀ s : ℝ, Solution s)
    {s r : ℝ} (L : LinearizedSolution (family s)) (hr : 0 ≤ r) :
    HasDerivAt (fun a => (family a).u r) (L.P r) s ∧
      HasDerivAt (fun a => (family a).v r) (-L.Q r) s := by
  let C := (r^2*(1+Real.exp (s+1))*Real.exp ((1+Real.exp (s+1))*r^2)^2*
    Real.exp ((1+Real.exp (s+1))*r^2))
  have hbound (h : ℝ) (hh : |h| ≤ 1) :=
    linearization_quadratic_error (family s) (family (s+h)) L hh hr
  constructor
  · apply hasDerivAt_of_quadratic_remainder (C := C)
    intro h hh
    have hb := hbound h hh
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans hb
  · apply hasDerivAt_of_quadratic_remainder (C := C)
    intro h hh
    have hb := hbound h hh
    have he : (family (s+h)).v r-(family s).v r-h*(-L.Q r) =
        -((family s).v r-(family (s+h)).v r-h*L.Q r) := by ring
    rw [he, abs_neg]
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans hb

/-- The parameter derivatives inherit all strict signs and the logarithmic
growth already proved from the actual linearized radial equation. -/
theorem parameter_derivatives_strict (family : ∀ s : ℝ, Solution s)
    {s : ℝ} (L : LinearizedSolution (family s)) {r : ℝ} (hr : 0 < r) :
    1 < deriv (fun a => (family a).u r) s ∧
      0 < -deriv (fun a => (family a).v r) s := by
  have hd := parameter_derivative_identification family L hr.le
  rw [hd.1.deriv, hd.2.deriv, neg_neg]
  exact ⟨(L.strict.2.2 r hr).1,(L.strict.2.2 r hr).2.1⟩

end RadialShooting

#print axioms RadialShooting.linearization_source_bound
#print axioms RadialShooting.linearization_quadratic_error
#print axioms RadialShooting.hasDerivAt_of_quadratic_remainder
#print axioms RadialShooting.parameter_derivative_identification
#print axioms RadialShooting.parameter_derivatives_strict
