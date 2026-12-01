import Mathlib

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
namespace RadialPower.FineScales

/-- Exact first-component bookkeeping retains both the amplitude-times-shape
cross term and the difference of the actual and limiting shapes. -/
theorem first_height_error_decomposition (M A A₀ b b₀ s s₀ q:ℝ) :
    |M-A₀*(1+b₀+s₀/q)| ≤ |M-A*(1+s/q)|+|A-A₀*(1+b)|+
      |A₀| * |b-b₀|+|A-A₀| * |s|/|q|+|A₀| * |s-s₀|/|q| := by
  have he:M-A₀*(1+b₀+s₀/q)=(M-A*(1+s/q))+(A-A₀*(1+b))+
      A₀*(b-b₀)+(A-A₀)*s/q+A₀*(s-s₀)/q:=by ring
  rw [he]
  calc
    _ ≤ |(M-A*(1+s/q))+(A-A₀*(1+b))+A₀*(b-b₀)+(A-A₀)*s/q|+
        |A₀*(s-s₀)/q|:=abs_add_le _ _
    _ ≤ (|(M-A*(1+s/q))+(A-A₀*(1+b))+A₀*(b-b₀)|+|(A-A₀)*s/q|)+
        |A₀*(s-s₀)/q|:=add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|(M-A*(1+s/q))+(A-A₀*(1+b))|+|A₀*(b-b₀)|)+|(A-A₀)*s/q|)+
        |A₀*(s-s₀)/q|:=by gcongr; exact abs_add_le _ _
    _ ≤ (((|M-A*(1+s/q)|+|A-A₀*(1+b)|)+|A₀*(b-b₀)|)+|(A-A₀)*s/q|)+
        |A₀*(s-s₀)/q|:=by gcongr; exact abs_add_le _ _
    _ = _:=by rw [abs_mul,abs_div,abs_mul,abs_div,abs_mul]

theorem second_height_error_decomposition (M B B₀ b b₀:ℝ) :
    |M-B₀*(1+b₀)| ≤ |M-B|+|B-B₀*(1+b)|+|B₀| * |b-b₀| := by
  have he:M-B₀*(1+b₀)=(M-B)+(B-B₀*(1+b))+B₀*(b-b₀):=by ring
  rw [he]
  exact (abs_add_le _ _).trans (by
    rw [abs_mul]
    exact add_le_add (abs_add_le _ _) le_rfl)

/-- A finite quantitative assembly of the peak, amplitude, matching and
shape errors. All six input bounds are separate upstream estimates. -/
theorem peak_height_error_budget
    {p κ k₀ W A B A₀ B₀ Mu Mv bU bV bU₀ bV₀ s s₀
      Cp Ca Cm Da S H E:ℝ}
    (hp:0 < p) (hk₀:0 < k₀) (hκ:k₀ ≤ κ) (hW:1 ≤ W)
    (hS:0 ≤ S) (hH:0 ≤ H) (hE:0 ≤ E) (hCm:0 ≤ Cm) (hDa:0 ≤ Da)
    (hA₀:|A₀| ≤ E) (hB₀:|B₀| ≤ E)
    (hpeak:|Mu-A*(1+s/(κ*p))|+|Mv-B| ≤ Cp*W^2/p^2)
    (hamp:|A-A₀*(1+bU)|+|B-B₀*(1+bV)| ≤ Ca*W^2/p^2)
    (hcoarse:|A-A₀| ≤ Da*W/p)
    (hbu:|bU-bU₀| ≤ 2*Cm/(k₀*p^2))
    (hbv:|bV-bV₀| ≤ 2*Cm/p^2)
    (hs:|s| ≤ S) (hsdiff:|s-s₀| ≤ H/p) :
    |Mu-A₀*(1+bU₀+s₀/(κ*p))|+|Mv-B₀*(1+bV₀)| ≤
      (Cp+Ca+2*E*Cm/k₀+2*E*Cm+Da*S/k₀+E*H/k₀)*W^2/p^2 := by
  have hκ0:0 < κ:=hk₀.trans_le hκ
  have hq:0 < κ*p:=mul_pos hκ0 hp
  have hW0:0 ≤ W:=by linarith
  have hW2:1 ≤ W^2:=by nlinarith
  have hWW:W ≤ W^2:=by nlinarith
  have hqp:k₀*p ≤ κ*p:=mul_le_mul_of_nonneg_right hκ hp.le
  have hcu:|A₀| * |bU-bU₀| ≤ (2*E*Cm/k₀)*W^2/p^2:=by
    calc
      _ ≤ E*(2*Cm/(k₀*p^2)):=mul_le_mul hA₀ hbu (abs_nonneg _) hE
      _ = (2*E*Cm/k₀)/p^2:=by ring
      _ ≤ (2*E*Cm/k₀)*W^2/p^2:=div_le_div_of_nonneg_right (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hW2 (show 0 ≤ 2*E*Cm/k₀ by positivity)) (sq_nonneg p)
  have hcv:|B₀| * |bV-bV₀| ≤ (2*E*Cm)*W^2/p^2:=by
    calc
      _ ≤ E*(2*Cm/p^2):=mul_le_mul hB₀ hbv (abs_nonneg _) hE
      _ = (2*E*Cm)/p^2:=by ring
      _ ≤ (2*E*Cm)*W^2/p^2:=div_le_div_of_nonneg_right (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hW2 (show 0 ≤ 2*E*Cm by positivity)) (sq_nonneg p)
  have hx:|A-A₀| * |s|/|κ*p| ≤ (Da*S/k₀)*W^2/p^2:=by
    rw [abs_of_pos hq]
    calc
      _ ≤ (Da*W/p)*S/(κ*p):=by gcongr
      _ ≤ (Da*W/p)*S/(k₀*p):=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hk₀ hp) hqp
      _ = (Da*S/k₀)*W/p^2:=by ring
      _ ≤ (Da*S/k₀)*W^2/p^2:=by gcongr
  have hd:|A₀| * |s-s₀|/|κ*p| ≤ (E*H/k₀)*W^2/p^2:=by
    rw [abs_of_pos hq]
    calc
      _ ≤ E*(H/p)/(κ*p):=by gcongr
      _ ≤ E*(H/p)/(k₀*p):=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hk₀ hp) hqp
      _ = (E*H/k₀)/p^2:=by ring
      _ ≤ (E*H/k₀)*W^2/p^2:=div_le_div_of_nonneg_right (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hW2 (show 0 ≤ E*H/k₀ by positivity)) (sq_nonneg p)
  have hu:=first_height_error_decomposition Mu A A₀ bU bU₀ s s₀ (κ*p)
  have hv:=second_height_error_decomposition Mv B B₀ bV bV₀
  calc
    _ ≤ Cp*W^2/p^2+Ca*W^2/p^2+
        (2*E*Cm/k₀)*W^2/p^2+(2*E*Cm)*W^2/p^2+
        (Da*S/k₀)*W^2/p^2+(E*H/k₀)*W^2/p^2:=by linarith
    _ = _:=by ring

theorem normalized_pair_height_error_le {A₀ B₀:ℝ} (hA₀:1 ≤ A₀) (hB₀:1 ≤ B₀)
    (Mu Mv u v:ℝ) :
    |Mu/A₀-u|+|Mv/B₀-v| ≤ |Mu-A₀*u|+|Mv-B₀*v| := by
  have ha:0 < A₀:=by linarith
  have hb:0 < B₀:=by linarith
  have heU:Mu/A₀-u=(Mu-A₀*u)/A₀:=by field_simp
  have heV:Mv/B₀-v=(Mv-B₀*v)/B₀:=by field_simp
  rw [heU,heV,abs_div,abs_div,abs_of_pos ha,abs_of_pos hb]
  apply add_le_add
  · exact div_le_self (abs_nonneg _) hA₀
  · exact div_le_self (abs_nonneg _) hB₀

end RadialPower.FineScales
