import PeakComparison

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE

/-- Local upper comparison on any compactly contained subdomain. The only
error is the actual boundary bound, proved by the maximum principle on
the positive set; no local comparison is assumed. -/
theorem local_upper_linear_comparison {D : Domain} {p q M c b : ℝ}
    (Z : Solution D p q) (B : Domain) (hBD : closure B.region⊆D.region)
    (hp : 0 < p) (hpq : p ≤ q) (_hM : 0 < M) (hc : 0 < c) (hb : 0 ≤ b)
    (hcoeff : c^(p+1)=M^(q-p))
    (hmax : ∀x∈B.region,Z.u x ≤ M)
    (hboundary : ∀x∈frontier B.region,Z.v x ≤ b) :
    ∀x∈closure B.region,Z.v x ≤ c*Z.u x+b := by
  have huC := Z.continuous_u.mono (hBD.trans subset_closure)
  have hvC := Z.continuous_v.mono (hBD.trans subset_closure)
  have hbound := nonpos_of_laplacian_positive_on_positive B
    (f:=fun x=>Z.v x-c*Z.u x-b)
    ((hvC.sub (continuousOn_const.mul huC)).sub continuousOn_const)
    (fun x hx=>((Z.smooth_v x (hBD (subset_closure hx))).sub
      (contDiffAt_const.mul (Z.smooth_u x (hBD (subset_closure hx))))).sub contDiffAt_const)
    (fun x hx=>by
      have hu := Z.positive_u x (hBD (frontier_subset_closure hx))
      have hv := hboundary x hx
      nlinarith)
    (fun x hx hpos=>?_) 
  · intro x hx
    linarith [hbound x hx]
  have hxD := hBD (subset_closure hx)
  have hu := Z.positive_u x hxD
  have hv := Z.positive_v x hxD
  have hpow : (c*Z.u x)^p < (Z.v x)^p :=
    Real.rpow_lt_rpow (by positivity) (by linarith) hp
  have hmono := Real.rpow_le_rpow hu.le (hmax x hx) (sub_nonneg.mpr hpq)
  have hpowu : (Z.u x)^q ≤ c*(c*Z.u x)^p := by
    calc
      (Z.u x)^q=(Z.u x)^p*(Z.u x)^(q-p) := by
        rw [←Real.rpow_add hu]
        congr 1
        ring
      _ ≤ (Z.u x)^p*M^(q-p) :=
        mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hu.le _)
      _ = c*(c*Z.u x)^p := by
        rw [←hcoeff,Real.rpow_add hc,Real.rpow_one,Real.mul_rpow hc.le hu.le]
        ring
  have hstrict := mul_lt_mul_of_pos_left hpow hc
  have hΔ : Laplacian.laplacian (fun y=>Z.v y-c*Z.u y-b) x=
      Laplacian.laplacian Z.v x-c*Laplacian.laplacian Z.u x := by
    have hdu := Z.smooth_u x hxD
    have hdv := Z.smooth_v x hxD
    have h1 : Laplacian.laplacian (fun y=>Z.v y-c*Z.u y-b) x=
        Laplacian.laplacian (fun y=>Z.v y-c*Z.u y) x-Laplacian.laplacian (fun _ : Plane=>b) x :=
      (hdv.sub (contDiffAt_const.mul hdu)).laplacian_sub contDiffAt_const
    have h2 : Laplacian.laplacian (fun y=>Z.v y-c*Z.u y) x=
        Laplacian.laplacian Z.v x-Laplacian.laplacian (fun y=>c*Z.u y) x :=
      hdv.laplacian_sub (contDiffAt_const.mul hdu)
    have h3 : Laplacian.laplacian (fun y=>c*Z.u y) x=c*Laplacian.laplacian Z.u x :=
      laplacian_smul c hdu
    rw [h1,h2,h3,laplacian_const,Pi.zero_apply,sub_zero]
  rw [hΔ]
  have heu := Z.equation_u x hxD
  have hev := Z.equation_v x hxD
  nlinarith

/-- The manuscript local comparison uses the true local maximum of u.
Together with the global lower comparison this retains the precise
power r=(q+1)/(p+1) and a physical boundary error. -/
theorem local_peak_pointwise_comparison {D : Domain} {p q b : ℝ}
    (Z : Solution D p q) (B : Domain) (hBD : closure B.region⊆D.region)
    (hp : 0 < p) (hpq : p ≤ q) (hb : 0 ≤ b)
    (hboundary : ∀x∈frontier B.region,Z.v x ≤ b) :
    ∀x∈closure B.region,
      lowerCoefficient p q*(Z.u x)^(peakRatio p q) ≤ Z.v x ∧
      Z.v x ≤ (peak B Z.u)^(peakRatio p q-1)*Z.u x+b := by
  have hUc := Z.continuous_u.mono (hBD.trans subset_closure)
  have hM := peak_pos B hUc (fun x hx=>Z.positive_u x (hBD (subset_closure hx)))
  have hc : 0 < (peak B Z.u)^(peakRatio p q-1) := Real.rpow_pos_of_pos hM _
  have hcoeff : ((peak B Z.u)^(peakRatio p q-1))^(p+1)=(peak B Z.u)^(q-p) := by
    rw [←Real.rpow_mul hM.le]
    congr 1
    unfold peakRatio
    field_simp
    ring
  have hupper := local_upper_linear_comparison Z B hBD hp hpq hM hc hb hcoeff
    (fun x hx=>le_peak B hUc (subset_closure hx)) hboundary
  intro x hx
  exact ⟨(Z.peak_pointwise_comparison hp hpq x (subset_closure (hBD hx))).1,hupper x hx⟩

/-- True local peak values satisfy the two-sided power sandwich with the
same boundary error; both maxima are taken on the same physical core. -/
theorem local_peak_power_sandwich {D : Domain} {p q b : ℝ}
    (Z : Solution D p q) (B : Domain) (hBD : closure B.region⊆D.region)
    (hp : 0 < p) (hpq : p ≤ q) (hb : 0 ≤ b)
    (hboundary : ∀x∈frontier B.region,Z.v x ≤ b) :
    lowerCoefficient p q*(peak B Z.u)^(peakRatio p q) ≤ peak B Z.v ∧
      peak B Z.v ≤ (peak B Z.u)^(peakRatio p q)+b := by
  have hUc := Z.continuous_u.mono (hBD.trans subset_closure)
  have hVc := Z.continuous_v.mono (hBD.trans subset_closure)
  have hM := peak_pos B hUc (fun x hx=>Z.positive_u x (hBD (subset_closure hx)))
  obtain ⟨xu,hxu,hequ,_⟩ := peak_attained B hUc
  obtain ⟨xv,hxv,heqv,_⟩ := peak_attained B hVc
  have hlo := (local_peak_pointwise_comparison Z B hBD hp hpq hb hboundary xu hxu).1
  rw [hequ] at hlo
  have hup := (local_peak_pointwise_comparison Z B hBD hp hpq hb hboundary xv hxv).2
  rw [heqv] at hup
  refine ⟨hlo.trans (le_peak B hVc hxu),hup.trans ?_⟩
  calc
    _ ≤ (peak B Z.u)^(peakRatio p q-1)*peak B Z.u+b := by
      gcongr
      exact le_peak B hUc hxv
    _ = (peak B Z.u)^(peakRatio p q)+b := by
      rw [←Real.rpow_add_one hM.ne']
      congr 2
      ring

end PlanarArxiv.Multicore
