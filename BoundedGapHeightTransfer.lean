import BoundedGapHeightCoefficients
import BoundedGapLeadingAmplitudes

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
namespace RadialPower.BoundedGap
open RadialShooting Matching ProjectionCell ProjectedLinear

/-- Exact normalization bookkeeping, including the product of both
first-order terms. -/
theorem height_normalization_error (M E E₀ b b₀ t:ℝ) (hE:E≠0) :
    |M/E₀-(1+b₀+t)| ≤ |E/E₀| *|M/E-(1+b)|+
      |E/E₀| *|b-b₀|+|E/E₀-(1+t)| *(1+|b₀|)+|t| *|b₀| := by
  have he:M/E₀-(1+b₀+t)=(E/E₀)*(M/E-(1+b))+(E/E₀)*(b-b₀)+
      (E/E₀-(1+t))*(1+b₀)+t*b₀:=by
    field_simp
    ring
  rw [he]
  calc
    _≤|(E/E₀)*(M/E-(1+b))+(E/E₀)*(b-b₀)+(E/E₀-(1+t))*(1+b₀)|+|t*b₀|:=abs_add_le _ _
    _≤(|(E/E₀)*(M/E-(1+b))+(E/E₀)*(b-b₀)|+|(E/E₀-(1+t))*(1+b₀)|)+|t*b₀|:=by gcongr; exact abs_add_le _ _
    _≤((|(E/E₀)*(M/E-(1+b))|+|(E/E₀)*(b-b₀)|)+|(E/E₀-(1+t))*(1+b₀)|)+|t*b₀|:=by gcongr; exact abs_add_le _ _
    _≤_:=by
      simp only [abs_mul]
      gcongr
      simpa only [abs_one] using abs_add_le (1:ℝ) b₀

/-- A paired second-order budget with the actual normalization factors
and both signed amplitude shifts. -/
theorem paired_height_transfer_budget
    {p W Mu Mv Eu Ev E₀ bU bV b₀ tU tV R C Cb D T A:ℝ}
    (hp:0<p) (hW:1≤W) (hWp:W≤2*p)
    (hR:0≤R) (_hC:0≤C) (hCb:0≤Cb) (hD:0≤D) (hT:0≤T) (hA:0≤A)
    (hEu:Eu≠0) (hEv:Ev≠0)
    (hru:|Eu/E₀|≤R) (hrv:|Ev/E₀|≤R)
    (hFine:|Mu/Eu-(1+bU)|+|Mv/Ev-(1+bV)|≤C*W^2/p^2)
    (hb:|bU-b₀|+|bV-b₀|≤Cb*W/p^2)
    (hb₀:|b₀|≤D*W/p)
    (hAmp:|Eu/E₀-(1+tU)|+|Ev/E₀-(1+tV)|≤A/p^2)
    (ht:|tU|+|tV|≤T/p) :
    |Mu/E₀-(1+b₀+tU)|+|Mv/E₀-(1+b₀+tV)|≤
      (R*C+R*Cb+A*(1+2*D)+T*D)*W^2/p^2 := by
  have hw0:0≤W:=by linarith
  have hw2:1≤W^2:=by nlinarith
  have hww:W≤W^2:=by nlinarith
  have hbsmall:|b₀|≤2*D:=hb₀.trans (by
    exact (div_le_iff₀ hp).mpr (by nlinarith))
  have h1:=height_normalization_error Mu Eu E₀ bU b₀ tU hEu
  have h2:=height_normalization_error Mv Ev E₀ bV b₀ tV hEv
  have hf:R*(|Mu/Eu-(1+bU)|+|Mv/Ev-(1+bV)|)≤R*C*W^2/p^2:=by
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hFine hR
  have hb':R*(|bU-b₀|+|bV-b₀|)≤R*Cb*W^2/p^2:=by
    calc
      _≤R*(Cb*W/p^2):=mul_le_mul_of_nonneg_left hb hR
      _≤R*Cb*W^2/p^2:=by calc
        R*(Cb*W/p^2)=R*Cb*W/p^2:=by ring
        _≤_:=by gcongr
  have ha':(|Eu/E₀-(1+tU)|+|Ev/E₀-(1+tV)|)*(1+|b₀|)≤A*(1+2*D)*W^2/p^2:=by
    calc
      _≤(A/p^2)*(1+2*D):=mul_le_mul hAmp (by linarith) (by positivity) (by positivity)
      _=A*(1+2*D)/p^2:=by ring
      _≤_:=by
        apply div_le_div_of_nonneg_right _ (sq_nonneg p)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hw2 (show 0≤A*(1+2*D) by positivity)
  have ht':(|tU|+|tV|)*|b₀|≤T*D*W^2/p^2:=by
    calc
      _≤(T/p)*(D*W/p):=mul_le_mul ht hb₀ (abs_nonneg _) (by positivity)
      _=T*D*W/p^2:=by ring
      _≤_:=by gcongr
  have hru1:=mul_le_mul_of_nonneg_right hru (abs_nonneg (Mu/Eu-(1+bU)))
  have hrv1:=mul_le_mul_of_nonneg_right hrv (abs_nonneg (Mv/Ev-(1+bV)))
  have hru2:=mul_le_mul_of_nonneg_right hru (abs_nonneg (bU-b₀))
  have hrv2:=mul_le_mul_of_nonneg_right hrv (abs_nonneg (bV-b₀))
  calc
    _≤R*C*W^2/p^2+R*Cb*W^2/p^2+A*(1+2*D)*W^2/p^2+T*D*W^2/p^2:=by
      nlinarith only [h1,h2,hf,hb',ha',ht',hru1,hrv1,hru2,hrv2]
    _=_:=by ring

/-- Both literal fine-height formulas imply the bounded signed-gap formulas.
The only height premise is the already proved fine expansion; all changes
in the actual radial constants and normalization are derived internally. -/
theorem fine_heights_to_signed_gap {Θ B Cfine:ℝ}
    (hΘ:0≤Θ) (hB:0≤B) (hCfine:0≤Cfine) :
    ∃C:ℝ,0<C ∧ ∀p θ Φ Mu Mv:ℝ,Real.exp 1≤p→2*Θ≤p→|θ|≤Θ→|Φ|≤B→
      let κ:=1+θ/p
      (|Mu/Real.exp (1/(1+κ))-
          (1+(-Real.log p+2*concentrationRate κ+4*Real.pi*Φ+
            2*radialLambda κ+massRatioParameter globalSolution κ)/(κ*p))|+
       |Mv/Real.exp (κ/(1+κ))-
          (1+(-Real.log p-Real.log κ+2*concentrationRate κ/κ+
            4*Real.pi*Φ+2*radialLambda κ)/p)|≤Cfine*(Real.log p)^2/p^2)→
      |Mu/Real.exp (1/2)-
          (1+(-Real.log p+4*Real.pi*Φ+2*radialLambda 1+1/2-θ/4)/p)|+
      |Mv/Real.exp (1/2)-
          (1+(-Real.log p+4*Real.pi*Φ+2*radialLambda 1+1/2+θ/4)/p)|
        ≤C*(Real.log p)^2/p^2 := by
  obtain ⟨Cb,D,hCb,hD,hb⟩:=signed_gap_height_coefficients hΘ hB
  let K:=Real.exp 1*Cfine+Real.exp 1*Cb+(5/2)*Θ^2*(1+2*D)+(Θ/2)*D
  have hK:0≤K:=by dsimp [K]; positivity
  refine ⟨4*K+1,by positivity,?_⟩
  intro p θ Φ Mu Mv hpE hlarge hθ hΦ κ hFine
  have hp1:1≤p:=(Real.one_le_exp (by norm_num : (0:ℝ)≤1)).trans hpE
  have hp:0<p:=lt_of_lt_of_le (Real.exp_pos 1) hpE
  have hlog:1≤Real.log p:=by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hpE
  have hlog0:0≤Real.log p:=by linarith
  have hlogp:Real.log p≤p-1:=Real.log_le_sub_one_of_pos hp
  have hk:=signed_gap_leading_rates hp hΘ hθ hlarge
  have hk0:0<κ:=by linarith [hk.1]
  have hratioU:|Real.exp (1/(1+κ))/Real.exp (1/2)|≤Real.exp 1:=by
    rw [←Real.exp_sub,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hh:1/(1+κ)≤1:=(div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hratioV:|Real.exp (κ/(1+κ))/Real.exp (1/2)|≤Real.exp 1:=by
    rw [←Real.exp_sub,abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hh:κ/(1+κ)≤1:=(div_le_one (by positivity)).mpr (by linarith)
    linarith
  have hb':=hb p θ Φ hp1 hlarge hθ hΦ
  have hamp:=signed_gap_leading_amplitudes hp hΘ hθ hlarge
  have ht:|(-θ/(4*p))|+|θ/(4*p)|≤(Θ/2)/p:=by
    rw [abs_div,abs_neg,abs_div,abs_of_pos (by positivity : 0<4*p)]
    calc
      _≤Θ/(4*p)+Θ/(4*p):=add_le_add (div_le_div_of_nonneg_right hθ (by positivity))
        (div_le_div_of_nonneg_right hθ (by positivity))
      _=_:=by ring
  have hFine':_≤Cfine*(1+Real.log p)^2/p^2:=hFine.trans (by
    apply div_le_div_of_nonneg_right _ (sq_nonneg p)
    apply mul_le_mul_of_nonneg_left _ hCfine
    nlinarith)
  have hh:=paired_height_transfer_budget hp (by linarith : 1≤1+Real.log p)
    (by linarith : 1+Real.log p≤2*p) (Real.exp_pos 1).le hCfine hCb.le hD.le
    (show 0≤Θ/2 by positivity) (show 0≤(5/2)*Θ^2 by positivity)
    (Real.exp_ne_zero _) (Real.exp_ne_zero _) hratioU hratioV hFine' hb'.1 hb'.2
    (by simpa only [sub_eq_add_neg,neg_div] using hamp) ht
  have heU:(1+(-Real.log p+4*Real.pi*Φ+2*radialLambda 1+1/2)/p+-θ/(4*p))=
      1+(-Real.log p+4*Real.pi*Φ+2*radialLambda 1+1/2-θ/4)/p:=by ring
  have heV:(1+(-Real.log p+4*Real.pi*Φ+2*radialLambda 1+1/2)/p+θ/(4*p))=
      1+(-Real.log p+4*Real.pi*Φ+2*radialLambda 1+1/2+θ/4)/p:=by ring
  rw [heU,heV] at hh
  calc
    _≤K*(1+Real.log p)^2/p^2:=hh
    _≤(4*K+1)*(Real.log p)^2/p^2:=by
      apply div_le_div_of_nonneg_right _ (sq_nonneg p)
      nlinarith [mul_nonneg hK (show 0≤4*(Real.log p)^2-(1+Real.log p)^2 by nlinarith)]

end RadialPower.BoundedGap
