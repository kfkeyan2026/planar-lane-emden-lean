import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace RadialPower.ProjectedLinear

theorem radial_tail_absorption {R delta r sigma m : Real}
    (hR : 0 < R) (hd : 0 < delta) (hr : R * delta <= r)
    (hsig : 0 < sigma) (hm : 2 + sigma < m) :
    delta ^ (-2 : Real) * (1 + r / delta) ^ (-m) <=
      R ^ (-(m - 2)) * (R * delta) ^ sigma * r ^ (-(2 + sigma)) := by
  let s : Real := r / delta
  have hrpos : 0 < r := lt_of_lt_of_le (mul_pos hR hd) hr
  have hs : 0 < s := div_pos hrpos hd
  have hRs : R <= s := (le_div_iff₀ hd).2 hr
  have hrs : r = delta * s := by
    dsimp [s]
    field_simp
  have hmpos : 0 < m := by linarith
  have hfirst : (1 + s) ^ (-m) <= s ^ (-m) :=
    Real.rpow_le_rpow_of_nonpos hs (by linarith) (by linarith)
  have htail :
      s ^ (-(m - 2 - sigma)) <= R ^ (-(m - 2 - sigma)) :=
    Real.rpow_le_rpow_of_nonpos hR hRs (by linarith)
  have hsplit :
      s ^ (-m) =
        s ^ (-(2 + sigma)) * s ^ (-(m - 2 - sigma)) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hRp :
      R ^ (-(m - 2)) * R ^ sigma =
        R ^ (-(m - 2 - sigma)) := by
    rw [← Real.rpow_add hR]
    congr 1
    ring
  have hdp :
      delta ^ sigma * delta ^ (-(2 + sigma)) =
        delta ^ (-2 : Real) := by
    rw [← Real.rpow_add hd]
    congr 1
    ring
  have hrestore :
      R ^ (-(m - 2)) * (R * delta) ^ sigma *
          r ^ (-(2 + sigma)) =
        delta ^ (-2 : Real) * s ^ (-(2 + sigma)) *
          R ^ (-(m - 2 - sigma)) := by
    calc
      R ^ (-(m - 2)) * (R * delta) ^ sigma *
          r ^ (-(2 + sigma)) =
          (R ^ (-(m - 2)) * R ^ sigma) *
            (delta ^ sigma * delta ^ (-(2 + sigma))) *
            s ^ (-(2 + sigma)) := by
              rw [hrs, Real.mul_rpow (le_of_lt hR) (le_of_lt hd),
                Real.mul_rpow (le_of_lt hd) (le_of_lt hs)]
              ring
      _ = delta ^ (-2 : Real) * s ^ (-(2 + sigma)) *
          R ^ (-(m - 2 - sigma)) := by
            rw [hRp, hdp]
            ring
  change delta ^ (-2 : Real) * (1 + s) ^ (-m) <= _
  calc
    delta ^ (-2 : Real) * (1 + s) ^ (-m) <=
        delta ^ (-2 : Real) * s ^ (-m) :=
      mul_le_mul_of_nonneg_left hfirst
        (Real.rpow_nonneg (le_of_lt hd) _)
    _ = (delta ^ (-2 : Real) * s ^ (-(2 + sigma))) *
        s ^ (-(m - 2 - sigma)) := by
          rw [hsplit]
          ring
    _ <= (delta ^ (-2 : Real) * s ^ (-(2 + sigma))) *
        R ^ (-(m - 2 - sigma)) :=
      mul_le_mul_of_nonneg_left htail
        (mul_nonneg (Real.rpow_nonneg (le_of_lt hd) _)
          (Real.rpow_nonneg (le_of_lt hs) _))
    _ = R ^ (-(m - 2)) * (R * delta) ^ sigma *
        r ^ (-(2 + sigma)) := hrestore.symm

end RadialPower.ProjectedLinear
