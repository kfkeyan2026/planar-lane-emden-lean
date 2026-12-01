import RadialShootingParameterDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Filter MeasureTheory PlanarRadial
open scoped Topology
noncomputable section

namespace RadialShooting

lemma RegularEquation.div_const {w dw f : ℝ → ℝ}
    (h : RegularEquation w dw f) (c : ℝ) :
    RegularEquation (fun r => w r/c) (fun r => dw r/c) (fun r => f r/c) := by
  simpa only [div_eq_mul_inv, mul_comm] using h.const_mul c⁻¹

lemma exp_quotient_remainder {x y A h : ℝ} (hx : x ≤ A) (hy : y ≤ A) :
    |(Real.exp y-Real.exp x)/h-Real.exp x*((y-x)/h)| ≤
      Real.exp A*|y-x|^2/|h| := by
  have he : (Real.exp y-Real.exp x)/h-Real.exp x*((y-x)/h) =
      (Real.exp y-Real.exp x-Real.exp x*(y-x))/h := by ring
  rw [he, abs_div]
  exact div_le_div_of_nonneg_right (exp_remainder_bound hx hy) (abs_nonneg h)

lemma exp_quotient_difference {x y z A h k : ℝ}
    (hx : x ≤ A) (hy : y ≤ A) (hz : z ≤ A) :
    |(Real.exp y-Real.exp x)/h-(Real.exp z-Real.exp x)/k| ≤
      Real.exp A*|(y-x)/h-(z-x)/k|+
        Real.exp A*(|y-x|^2/|h|+|z-x|^2/|k|) := by
  have hyb := exp_quotient_remainder (h := h) hx hy
  have hzb := exp_quotient_remainder (h := k) hx hz
  have hid : (Real.exp y-Real.exp x)/h-(Real.exp z-Real.exp x)/k =
      Real.exp x*((y-x)/h-(z-x)/k)+
        (((Real.exp y-Real.exp x)/h-Real.exp x*((y-x)/h))-
          ((Real.exp z-Real.exp x)/k-Real.exp x*((z-x)/k))) := by ring
  rw [hid]
  have htri := (abs_add_le (Real.exp x*((y-x)/h-(z-x)/k))
    (((Real.exp y-Real.exp x)/h-Real.exp x*((y-x)/h))-
      ((Real.exp z-Real.exp x)/k-Real.exp x*((z-x)/k)))).trans
    (add_le_add_right (abs_sub _ _) _)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)] at htri
  have hxA := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx)
    (abs_nonneg ((y-x)/h-(z-x)/k))
  calc
    _ ≤ Real.exp x*|(y-x)/h-(z-x)/k|+
        (Real.exp A*|y-x|^2/|h|+Real.exp A*|z-x|^2/|k|) := by linarith
    _ = Real.exp x*|(y-x)/h-(z-x)/k|+
        Real.exp A*(|y-x|^2/|h|+|z-x|^2/|k|) := by ring
    _ ≤ _ := add_le_add hxA le_rfl

def quotientU (family : ∀ s : ℝ, Solution s) (s h r : ℝ) : ℝ :=
  ((family (s+h)).u r-(family s).u r)/h

def quotientV (family : ∀ s : ℝ, Solution s) (s h r : ℝ) : ℝ :=
  ((family s).v r-(family (s+h)).v r)/h

/-- Difference quotients of the actual shooting family satisfy a quantitative
Cauchy estimate. This theorem does not require any linearized solution. -/
theorem difference_quotients_cauchy_bound (family : ∀ s : ℝ, Solution s)
    {s h k R : ℝ} (hh0 : h ≠ 0) (hk0 : k ≠ 0)
    (hh : |h| ≤ 1) (hk : |k| ≤ 1) (hR : 0 ≤ R) :
    |quotientU family s h R-quotientU family s k R|+
      |quotientV family s h R-quotientV family s k R| ≤
      (R^2*(1+Real.exp (s+1))*Real.exp ((1+Real.exp (s+1))*R^2)^2*
        Real.exp ((1+Real.exp (s+1))*R^2))*(|h|+|k|) := by
  let A := s+1
  let C := 1+Real.exp A
  let K := Real.exp (C*R^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 ≤ K := (Real.exp_pos _).le
  have hs : s ≤ A := by dsimp [A]; linarith
  have hsh : s+h ≤ A := by dsimp [A]; linarith [le_abs_self h]
  have hsk : s+k ≤ A := by dsimp [A]; linarith [le_abs_self k]
  have hb := (family s).decrease_and_tendsto
  have hbH := (family (s+h)).decrease_and_tendsto
  have hbK := (family (s+k)).decrease_and_tendsto
  have hD := (((family (s+h)).equation_u.sub (family s).equation_u).div_const h).sub
    (((family (s+k)).equation_u.sub (family s).equation_u).div_const k)
  have hE := (((family s).equation_v.sub (family (s+h)).equation_v).div_const h).sub
    (((family s).equation_v.sub (family (s+k)).equation_v).div_const k)
  have hdiff (a : ℝ) (ha : s+a ≤ A) (t : ℝ) (ht : t ∈ Icc 0 R) :
      |(family (s+a)).u t-(family s).u t| ≤ |a| * K ∧
      |(family (s+a)).v t-(family s).v t| ≤ |a| * K := by
    have hl := solution_lipschitz (family s) (family (s+a)) hs ha ht.1
    have ht2 : t^2 ≤ R^2 := by nlinarith [ht.1, ht.2]
    have he : Real.exp (C*t^2) ≤ K := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht2 hC)
    have hem := mul_le_mul_of_nonneg_left he (abs_nonneg a)
    simp only [add_sub_cancel_left] at hl
    have hl' := hl.trans hem
    constructor <;> linarith [abs_nonneg ((family (s+a)).u t-(family s).u t),
      abs_nonneg ((family (s+a)).v t-(family s).v t)]
  have hsq {a d : ℝ} (ha : a ≠ 0) (hd : |d| ≤ |a| * K) :
      |d|^2/|a| ≤ K^2*|a| := by
    apply (div_le_iff₀ (abs_pos.mpr ha)).mpr
    have hx := pow_le_pow_left₀ (abs_nonneg d) hd 2
    nlinarith [sq_abs a]
  have hsource (t : ℝ) (ht : t ∈ Icc 0 R) :
      |((-Real.exp ((family (s+h)).v t))-(-Real.exp ((family s).v t)))/h-
        ((-Real.exp ((family (s+k)).v t))-(-Real.exp ((family s).v t)))/k|+
      |((-Real.exp ((family s).u t))-(-Real.exp ((family (s+h)).u t)))/h-
        ((-Real.exp ((family s).u t))-(-Real.exp ((family (s+k)).u t)))/k| ≤
      C*(|quotientU family s h t-quotientU family s k t|+
        |quotientV family s h t-quotientV family s k t|)+C*K^2*(|h|+|k|) := by
    have heU := exp_quotient_difference (h := h) (k := k)
      ((hb.2.2.1 t ht.1).1.trans hs) ((hbH.2.2.1 t ht.1).1.trans hsh)
      ((hbK.2.2.1 t ht.1).1.trans hsk)
    have heV := exp_quotient_difference (h := h) (k := k)
      (hb.2.2.1 t ht.1).2 (hbH.2.2.1 t ht.1).2 (hbK.2.2.1 t ht.1).2
    rw [Real.exp_zero, one_mul, one_mul] at heV
    have hHU := hsq hh0 (hdiff h hsh t ht).1
    have hHV := hsq hh0 (hdiff h hsh t ht).2
    have hKU := hsq hk0 (hdiff k hsk t ht).1
    have hKV := hsq hk0 (hdiff k hsk t ht).2
    have hqv : |((family (s+h)).v t-(family s).v t)/h-
        ((family (s+k)).v t-(family s).v t)/k| =
        |quotientV family s h t-quotientV family s k t| := by
      dsimp [quotientV]
      rw [show ((family (s+h)).v t-(family s).v t)/h-
          ((family (s+k)).v t-(family s).v t)/k =
          -(((family s).v t-(family (s+h)).v t)/h-
            ((family s).v t-(family (s+k)).v t)/k) by ring, abs_neg]
    rw [hqv] at heV
    have hsu : |((-Real.exp ((family s).u t))-(-Real.exp ((family (s+h)).u t)))/h-
        ((-Real.exp ((family s).u t))-(-Real.exp ((family (s+k)).u t)))/k| =
        |(Real.exp ((family (s+h)).u t)-Real.exp ((family s).u t))/h-
          (Real.exp ((family (s+k)).u t)-Real.exp ((family s).u t))/k| := by
      congr 1
      ring
    have hsv : |((-Real.exp ((family (s+h)).v t))-(-Real.exp ((family s).v t)))/h-
        ((-Real.exp ((family (s+k)).v t))-(-Real.exp ((family s).v t)))/k| =
        |(Real.exp ((family (s+h)).v t)-Real.exp ((family s).v t))/h-
          (Real.exp ((family (s+k)).v t)-Real.exp ((family s).v t))/k| := by
      rw [show ((-Real.exp ((family (s+h)).v t))-(-Real.exp ((family s).v t)))/h-
          ((-Real.exp ((family (s+k)).v t))-(-Real.exp ((family s).v t)))/k =
          -((Real.exp ((family (s+h)).v t)-Real.exp ((family s).v t))/h-
            (Real.exp ((family (s+k)).v t)-Real.exp ((family s).v t))/k) by ring, abs_neg]
    rw [hsu,hsv]
    change _ ≤ C*(|((family (s+h)).u t-(family s).u t)/h-
      ((family (s+k)).u t-(family s).u t)/k|+|quotientV family s h t-quotientV family s k t|)+_
    have hUE := mul_le_mul_of_nonneg_left (add_le_add hHU hKU) (Real.exp_pos A).le
    have hqU := abs_nonneg (quotientU family s h t-quotientU family s k t)
    have hqV := mul_nonneg (Real.exp_pos A).le (abs_nonneg (quotientV family s h t-quotientV family s k t))
    dsimp [C,quotientU] at *
    nlinarith
  have hmain := pair_forcing_bound hD hE (C := C) (H := C*K^2*(|h|+|k|))
    hC (by positivity) hR hsource
  simp only [(family (s+h)).initial_u,(family (s+k)).initial_u,(family s).initial_u,
    (family s).initial_v,(family (s+h)).initial_v,(family (s+k)).initial_v,
    sub_self,zero_div,abs_zero,zero_add,add_sub_cancel_left,div_self hh0,div_self hk0] at hmain
  convert! hmain using 1
  dsimp [C,K,A]
  ring

end RadialShooting

#print axioms RadialShooting.exp_quotient_difference
#print axioms RadialShooting.difference_quotients_cauchy_bound
