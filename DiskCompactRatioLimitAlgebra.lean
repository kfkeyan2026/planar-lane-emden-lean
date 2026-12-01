import LinearMatchedMassLimits

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
noncomputable section
open Set
namespace RadialPower.DiskCompactRatio

theorem physical_value_mass_error {A B A₀ B₀ a b b₀ κ p k₀ M D K ea em s : ℝ}
    (hk : 0<k₀) (hκ : k₀≤κ) (hp : 0<p) (hM : 0≤M) (hD : 0≤D)
    (hb : 0≤b₀) (hbK : b₀≤K) (hA : |A|≤M) (hB : |B|≤M) (hs : |s|≤D)
    (haerr : |A-A₀|+|B-B₀|≤ea) (hmerr : |a-κ*b₀|+|b-b₀|≤em) :
    |A*(1+s/(κ*p))-A₀|+|B-B₀|+
      |A*a/κ-b₀*A₀|+|B*b-b₀*B₀| ≤
      (1+K)*ea+M*D/(k₀*p)+M*(1+1/k₀)*em := by
  have hkpos : 0<κ := hk.trans_le hκ
  have hK : 0≤K := hb.trans hbK
  have hcenter : |A*(1+s/(κ*p))-A₀| ≤ |A-A₀|+M*D/(k₀*p) := by
    calc
      _ = |(A-A₀)+A*s/(κ*p)| := by congr 1; ring
      _ ≤ |A-A₀|+|A*s/(κ*p)| := abs_add_le _ _
      _ ≤ |A-A₀|+M*D/(k₀*p) := by
        apply add_le_add_right
        rw [abs_div,abs_mul,abs_of_pos (mul_pos hkpos hp)]
        exact (div_le_div_of_nonneg_right (mul_le_mul hA hs (abs_nonneg _) hM)
          (mul_pos hkpos hp).le).trans
          (div_le_div_of_nonneg_left (mul_nonneg hM hD) (mul_pos hk hp)
            (mul_le_mul_of_nonneg_right hκ hp.le))
  have hfu : |A*a/κ-b₀*A₀| ≤ (M/k₀)*|a-κ*b₀|+K*|A-A₀| := by
    calc
      _ = |(A/κ)*(a-κ*b₀)+b₀*(A-A₀)| := by congr 1; field_simp; ring
      _ ≤ |(A/κ)*(a-κ*b₀)|+|b₀*(A-A₀)| := abs_add_le _ _
      _ ≤ (M/k₀)*|a-κ*b₀|+K*|A-A₀| := by
        rw [abs_mul,abs_mul,abs_div,abs_of_pos hkpos,abs_of_nonneg hb]
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            ((div_le_div_of_nonneg_right hA hkpos.le).trans
              (div_le_div_of_nonneg_left hM hk hκ)) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_right hbK (abs_nonneg _)
  have hfv : |B*b-b₀*B₀| ≤ M*|b-b₀|+K*|B-B₀| := by
    calc
      _ = |B*(b-b₀)+b₀*(B-B₀)| := by congr 1; ring
      _ ≤ |B*(b-b₀)|+|b₀*(B-B₀)| := abs_add_le _ _
      _ ≤ M*|b-b₀|+K*|B-B₀| := by
        rw [abs_mul,abs_mul,abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_right hB (abs_nonneg _))
          (mul_le_mul_of_nonneg_right hbK (abs_nonneg _))
  have ha := mul_le_mul_of_nonneg_left haerr (show 0≤1+K by linarith)
  have hm := mul_le_mul_of_nonneg_left hmerr (mul_nonneg hM (show 0≤1+1/k₀ by positivity))
  have haux₁ := mul_nonneg hM (abs_nonneg (a-κ*b₀))
  have haux₂ := mul_nonneg (div_nonneg hM hk.le) (abs_nonneg (b-b₀))
  have hm' : (M/k₀)*|a-κ*b₀|+M*|b-b₀| ≤ M*(1+1/k₀)*em := by
    calc
      _ ≤ (M+M/k₀)*(|a-κ*b₀|+|b-b₀|) := by nlinarith only [haux₁,haux₂]
      _ = M*(1+1/k₀)*(|a-κ*b₀|+|b-b₀|) := by ring
      _ ≤ _ := hm
  nlinarith only [hcenter,hfu,hfv,ha,hm']

end RadialPower.DiskCompactRatio
