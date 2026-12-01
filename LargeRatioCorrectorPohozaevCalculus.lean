import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 10000000

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace RadialShooting.LargeRatioCorrector

theorem logarithmic_corrector_pohozaev_derivative
    {U V X Y A B C D : ℝ → ℝ} (t lam : ℝ)
    (hU : HasDerivAt U (A t) t) (hV : HasDerivAt V (B t) t)
    (hX : HasDerivAt X (C t) t) (hY : HasDerivAt Y (D t) t)
    (hA : HasDerivAt A (-Real.exp (V t+2*t)) t)
    (hB : HasDerivAt B (-Real.exp (U t+2*t)) t)
    (hC : HasDerivAt C (-Real.exp (V t+2*t)*(Y t-(V t)^2/2)) t)
    (hD : HasDerivAt D (-Real.exp (U t+2*t)*(X t-lam*(U t)^2/2)) t) :
    HasDerivAt
      (fun z => A z*D z+B z*C z+
        Real.exp (V z+2*z)*(Y z-(V z)^2/2+V z-1)+
        Real.exp (U z+2*z)*(X z-lam*(U z)^2/2+lam*(U z-1)))
      (2*(Real.exp (V t+2*t)*(Y t-(V t)^2/2+V t-1)+
        Real.exp (U t+2*t)*(X t-lam*(U t)^2/2+lam*(U t-1)))) t := by
  have hVlog : HasDerivAt (fun z => V z + 2 * z) (B t + 2) t := by
    convert! hV.add ((hasDerivAt_id t).const_mul 2) using 1
    simp
  have hUlog : HasDerivAt (fun z => U z + 2 * z) (A t + 2) t := by
    convert! hU.add ((hasDerivAt_id t).const_mul 2) using 1
    simp
  have hEV := hVlog.exp
  have hEU := hUlog.exp
  have hQV :=
    ((hY.sub ((hV.pow 2).div_const 2)).add hV).sub_const 1
  have hQU :=
    (hX.sub (((hU.pow 2).const_mul lam).div_const 2)).add
      ((hU.sub_const 1).const_mul lam)
  have hsum :=
    (((hA.mul hD).add (hB.mul hC)).add (hEV.mul hQV)).add
      (hEU.mul hQU)
  convert! hsum using 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

end RadialShooting.LargeRatioCorrector
