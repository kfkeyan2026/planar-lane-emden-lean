import MatchingShiftedTaylor
import Mathlib.Analysis.Calculus.ContDiff.Operations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace PlanarMatching.Shifted
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def shiftedError (F f g : ℝ → E) (a ρ t : ℝ) : E :=
  F (a+ρ*t)-f a-ρ • (t • deriv f a+g a)

/-- The actual first derivative in t retains a quadratic rho error. The
finite approximation is compared with its actual C1 remainder in s. -/
theorem shifted_error_C1_bound {F f g : ℝ → E} {l u B C T a ρ t : ℝ}
    (hB : 0≤B) (hC : 0≤C) (hT : 0≤T) (hρ : ρ∈Icc 0 1)
    (hf : ∀ s∈Icc l u, ContDiffAt ℝ 2 f s)
    (hdd : ∀ s∈Icc l u, ‖deriv (deriv f) s‖≤B)
    (hg : ∀ s∈Icc l u, DifferentiableAt ℝ g s)
    (hgd : ∀ s∈Icc l u, ‖deriv g s‖≤B)
    (ha : a∈Icc l u) (hb : a+ρ*t∈Icc l u) (ht : |t|≤T)
    (hF : ContDiffAt ℝ 1 F (a+ρ*t))
    (hR : ‖F (a+ρ*t)-f (a+ρ*t)-ρ • g (a+ρ*t)‖+
      ‖deriv F (a+ρ*t)-deriv f (a+ρ*t)-ρ • deriv g (a+ρ*t)‖≤C*ρ^2) :
    ContDiffAt ℝ 1 (shiftedError F f g a ρ) t ∧
    ‖shiftedError F f g a ρ t‖+‖deriv (shiftedError F f g a ρ) t‖≤
      (2*C+B*(T^2+2*T+1))*ρ^2 := by
  let b := a+ρ*t
  have hba : |b-a|≤ρ*T := by
    dsimp [b]
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hρ.1]
    exact mul_le_mul_of_nonneg_left ht hρ.1
  have hba0 : 0≤ρ*T := mul_nonneg hρ.1 hT
  have hfT := first_order_taylor_bound hB hf hdd ha hb
  have hgT : ‖g b-g a‖≤B*|b-a| := by
    simpa only [Real.norm_eq_abs] using
      (convex_Icc l u).norm_image_sub_le_of_norm_deriv_le hg hgd ha hb
  have hR₀ : ‖F b-f b-ρ • g b‖≤C*ρ^2 :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hR
  have hR₁ : ‖deriv F b-deriv f b-ρ • deriv g b‖≤C*ρ^2 :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans hR
  have hval : ‖shiftedError F f g a ρ t‖≤(C+B*T^2+B*T)*ρ^2 := by
    have hid : shiftedError F f g a ρ t=
        (F b-f b-ρ • g b)+(f b-f a-(b-a) • deriv f a)+ρ • (g b-g a) := by
      dsimp [shiftedError,b]
      simp only [add_sub_cancel_left,smul_sub,smul_add,smul_smul]
      abel
    rw [hid]
    have hn := (norm_add_le ((F b-f b-ρ • g b)+(f b-f a-(b-a) • deriv f a))
      (ρ • (g b-g a))).trans (add_le_add
        (norm_add_le (F b-f b-ρ • g b) (f b-f a-(b-a) • deriv f a)) le_rfl)
    rw [norm_smul,Real.norm_of_nonneg hρ.1] at hn
    have hft : ‖f b-f a-(b-a) • deriv f a‖≤B*(ρ*T)^2 :=
      hfT.2.trans (mul_le_mul_of_nonneg_left (sq_le_sq₀ (abs_nonneg _) hba0 |>.mpr hba) hB)
    have hgt : ρ*‖g b-g a‖≤ρ*(B*(ρ*T)) :=
      mul_le_mul_of_nonneg_left (hgT.trans (mul_le_mul_of_nonneg_left hba hB)) hρ.1
    nlinarith [hn]
  have hderid : HasDerivAt (shiftedError F f g a ρ)
      (ρ • (deriv F b-deriv f a)) t := by
    have hh := ((hF.differentiableAt (by norm_num)).hasDerivAt.scomp t
      (((hasDerivAt_id t).const_mul ρ).const_add a)).sub_const (f a)
    have hp := (((hasDerivAt_id t).smul_const (deriv f a)).add_const (g a)).const_smul ρ
    convert! hh.sub hp using 1
    simp only [b,mul_one,one_smul,smul_sub]
  have hder : ‖deriv (shiftedError F f g a ρ) t‖≤(C+B*T+B)*ρ^2 := by
    rw [hderid.deriv,norm_smul,Real.norm_of_nonneg hρ.1]
    have hid : deriv F b-deriv f a=
        (deriv F b-deriv f b-ρ • deriv g b)+(deriv f b-deriv f a)+ρ • deriv g b := by abel
    have hn := norm_add_le
      ((deriv F b-deriv f b-ρ • deriv g b)+(deriv f b-deriv f a)) (ρ • deriv g b)
    have hn₂ := norm_add_le (deriv F b-deriv f b-ρ • deriv g b) (deriv f b-deriv f a)
    rw [← hid,norm_smul,Real.norm_of_nonneg hρ.1] at hn
    have hft : ‖deriv f b-deriv f a‖≤B*(ρ*T) :=
      hfT.1.trans (mul_le_mul_of_nonneg_left hba hB)
    have hgb := hgd b hb
    have hd : ‖deriv F b-deriv f a‖≤C*ρ^2+B*(ρ*T)+ρ*B := by
      nlinarith [mul_le_mul_of_nonneg_left hgb hρ.1]
    have hm := mul_le_mul_of_nonneg_left hd hρ.1
    have hc : C*ρ^2*ρ≤C*ρ^2 := mul_le_of_le_one_right (by positivity) hρ.2
    nlinarith
  have hc : ContDiffAt ℝ 1 (shiftedError F f g a ρ) t := by
    have hs : ContDiffAt ℝ 1 (fun x : ℝ=>a+ρ*x) t :=
      contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
    exact ((hF.comp t hs).sub
      contDiffAt_const).sub ((contDiffAt_id.smul contDiffAt_const).add contDiffAt_const |>.const_smul ρ)
  refine ⟨hc,?_⟩
  nlinarith [hval,hder]

end PlanarMatching.Shifted
