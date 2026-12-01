import LeastEnergyMinimizerVariation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace PlanarArxiv.GroundStateIndex

/-- The second derivative at a local minimum is nonnegative. The proof
uses the actual one-variable derivative test, not a convexity premise. -/
theorem second_derivative_nonneg_of_local_min {F F' : ℝ→ℝ} {d : ℝ}
    (hmin : IsLocalMin F 0)
    (hF : ∀ᶠt in 𝓝 (0:ℝ),HasDerivAt F (F' t) t)
    (hd : HasDerivAt F' d 0) : 0 ≤ d := by
  have h0 := hF.self_of_nhds
  have he : deriv F =ᶠ[𝓝 (0:ℝ)] F' := hF.mono fun _ ht=>ht.deriv
  have hdd : deriv (deriv F) 0=d := he.deriv_eq.trans hd.deriv
  by_contra hn
  have hneg : deriv (deriv F) 0<0 := by rw[hdd]; exact lt_of_not_ge hn
  have hmax := isLocalMax_of_deriv_deriv_neg hneg hmin.deriv_eq_zero h0.continuousAt
  have hc : F =ᶠ[𝓝 (0:ℝ)] fun _=>F 0 := by
    filter_upwards [hmin,hmax] with t ht hm
    exact le_antisymm hm ht
  have hz : deriv (deriv F) 0=0 := by simpa using hc.deriv.deriv_eq
  linarith

/-- A twice differentiable nonnegative quotient gap supplies its genuine
quadratic inequality. The two first variations vanish on the constrained
direction; no stability inequality is assumed. -/
theorem quotient_gap_second_variation
    {a b da db : ℝ→ℝ} {A B S r s E : ℝ}
    (hE : 0<E)
    (ha0 : a 0=E) (hb0 : b 0=E)
    (hscale : S*E^(r/s)=E)
    (hgap : ∀ᶠt in 𝓝 (0:ℝ),S*(b t)^(r/s)≤a t)
    (ha : ∀ᶠt in 𝓝 (0:ℝ),HasDerivAt a (da t) t)
    (hb : ∀ᶠt in 𝓝 (0:ℝ),HasDerivAt b (db t) t)
    (hda : HasDerivAt da A 0) (hdb : HasDerivAt db B 0)
    (hdb0 : db 0=0) :
    (r/s)*B≤A := by
  let z:=r/s
  let F:=fun t:ℝ=>a t-S*(b t)^z
  let D:=fun t:ℝ=>da t-S*(z*(b t)^(z-1)*db t)
  have hbpos : ∀ᶠt in 𝓝 (0:ℝ),0<b t :=
    (hb.self_of_nhds.continuousAt.eventually (lt_mem_nhds (hb0.symm ▸ hE)))
  have hFD : ∀ᶠt in 𝓝 (0:ℝ),HasDerivAt F (D t) t := by
    filter_upwards [ha,hb,hbpos] with t hat hbt hpos
    exact hat.sub (((Real.hasDerivAt_rpow_const (p:=z) (Or.inl hpos.ne')).comp t hbt).const_mul S)
  have hdpow : HasDerivAt (fun t:ℝ=>(b t)^(z-1)) 0 0 := by
    convert! ((Real.hasDerivAt_rpow_const (p:=z-1)
      (Or.inl (hb0.symm ▸ hE.ne'))).comp 0 hb.self_of_nhds) using 1
    rw[hdb0,mul_zero]
  have hDD : HasDerivAt D (A-S*(z*E^(z-1)*B)) 0 := by
    convert! hda.sub (((hdpow.const_mul z).mul hdb).const_mul S) using 1
    simp [hb0,hdb0]
  have hmin : IsLocalMin F 0 := by
    filter_upwards [hgap] with t ht
    change a 0-S*(b 0)^z≤a t-S*(b t)^z
    rw[ha0,hb0,hscale,sub_self]
    exact sub_nonneg.mpr ht
  have hnonneg:=second_derivative_nonneg_of_local_min hmin hFD hDD
  have hp : S*E^(z-1)=1 := by
    have hh : E^(z-1)*E=E^z := by
      calc
        E^(z-1)*E=E^(z-1)*E^(1:ℝ) := by rw[Real.rpow_one]
        _=E^((z-1)+1) := (Real.rpow_add hE _ _).symm
        _=E^z := by congr 1; ring
    have heq : (S*E^(z-1))*E=1*E := by rw[mul_assoc,hh,hscale,one_mul]
    exact (mul_right_cancel₀ hE.ne') heq
  have ht : S*(z*E^(z-1)*B)=z*B := by calc
    S*(z*E^(z-1)*B)=z*(S*E^(z-1))*B := by ring
    _=z*B := by rw[hp,mul_one]
  rw[ht] at hnonneg
  exact sub_nonneg.mp hnonneg

end PlanarArxiv.GroundStateIndex
