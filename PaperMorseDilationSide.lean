import PaperMorseDilationPairing
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy

/-- The true matched-dilation identity rules out a nonzero dilation
coefficient on the negative-index side, using only positivity of its Gram
mass, rather than a separately assumed spectral asymptotic expansion. -/
theorem dilation_coefficient_zero_of_negative_side
    {p lam s mass pair bd err:ℕ→ℝ} {c b J:ℝ}
    (hc:0<c) (hJ:0<J) (hp:∀ᶠn in atTop,0≤p n)
    (hlam:Tendsto lam atTop (𝓝 1)) (hle:∀ᶠn in atTop,lam n≤1)
    (hs:Tendsto s atTop (𝓝 (-8*c)))
    (hmass:Tendsto (fun n=>p n*mass n) atTop (𝓝 (-16*Real.pi*b)))
    (hpair:Tendsto pair atTop (𝓝 (2*c*b*J)))
    (hbd:Tendsto (fun n=>p n*bd n) atTop (𝓝 0))
    (herr:Tendsto (fun n=>p n*err n) atTop (𝓝 0))
    (hid:∀ᶠn in atTop,s n*(lam n*mass n)+bd n=(lam n-1)*pair n+err n) : b=0 := by
  by_contra hb
  have hbl:Tendsto (fun n=>pair n*b) atTop (𝓝 (2*c*b*J*b)):=hpair.mul_const b
  have hpos:0<2*c*b*J*b:=by
    nlinarith [mul_pos (mul_pos (by positivity : (0:ℝ)<2*c) hJ) (sq_pos_of_ne_zero hb)]
  have ht:=(((hs.mul (hlam.mul hmass)).add hbd).sub herr).mul_const b
  simp only [one_mul,add_zero,sub_zero] at ht
  have he:Tendsto (fun n=>p n*(lam n-1)*pair n*b) atTop
      (𝓝 (((-8*c)*(-16*Real.pi*b))*b)):=by
    apply ht.congr'
    filter_upwards [hid] with n hn
    nlinarith only [congrArg (fun z:ℝ=>p n*z*b) hn]
  have hnon:∀ᶠn in atTop,p n*(lam n-1)*pair n*b≤0:=by
    filter_upwards [hp,hle,hbl.eventually (Ioi_mem_nhds hpos)] with n hpn hln hbn
    have hh:=mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hpn (sub_nonpos.mpr hln)) hbn.le
    simpa only [mul_assoc] using hh
  have hh:=le_of_tendsto he hnon
  nlinarith [mul_pos (mul_pos (by positivity : (0:ℝ)<128*Real.pi) hc) (sq_pos_of_ne_zero hb)]

end PlanarArxiv.GroundStateEnergy
