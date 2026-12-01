import PaperMulticoreNormalizedComparison
import PaperMulticoreSmallPower

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE

theorem normalization_amplitude_ratio {p q N : ℝ} (hp : 0<p) (hq : 0<q) (hN : 0<N) :
    ((q/p)^(1/(q+1))*N^((p+1)/(q+1)))^(peakRatio p q)=
      (q/p)^(1/(p+1))*N := by
  have hκ := div_pos hq hp
  rw [Real.mul_rpow (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hN.le _),
    ←Real.rpow_mul hκ.le,←Real.rpow_mul hN.le]
  have he : (1/(q+1))*peakRatio p q=1/(p+1) := by unfold peakRatio; field_simp
  have he' : ((p+1)/(q+1))*peakRatio p q=1 := by unfold peakRatio; field_simp
  rw [he,he',Real.rpow_one]

theorem normalization_amplitude_inverse_factor {p q N : ℝ} (hp : 0<p) (hq : 0<q) (_hN : 0<N) :
    (q/p)^(-1/(q+1))*((q/p)^(1/(q+1))*N^((p+1)/(q+1)))=
      N^(peakRatio q p) := by
  have hκ := div_pos hq hp
  rw [←mul_assoc,←Real.rpow_add hκ]
  have he : -1/(q+1)+1/(q+1)=(0:ℝ) := by ring
  rw [he,Real.rpow_zero,one_mul]
  rfl

theorem ordered_core_normalized_center_bound {D : Domain} {p q b : ℝ}
    (Z : Solution D p q) (B : Domain) (hBD : closure B.region⊆D.region)
    (hp : 0<p) (hpq : p≤q) (hb : 0≤b)
    (hboundary : ∀x∈frontier B.region,Z.v x≤b)
    {ξ : Plane} (hξ : ξ∈closure B.region) (hmax : IsMaxOn Z.v (closure B.region) ξ)
    (hN : (1:ℝ)/2≤Z.v ξ) :
    let A := (q/p)^(1/(q+1))*(Z.v ξ)^((p+1)/(q+1))
    1-Z.u ξ/A≤|(q/p)^(-1/(p+1))-1|+2*b := by
  let N := Z.v ξ
  let A := (q/p)^(1/(q+1))*N^((p+1)/(q+1))
  change 1-Z.u ξ/A≤_
  have hq := hp.trans_le hpq
  have hNp : 0<N := by dsimp [N]; linarith
  have hAp : 0<A := by dsimp [A]; positivity
  have hPow : 0<A^(peakRatio p q) := Real.rpow_pos_of_pos hAp _
  have hκ1 : 1≤q/p := (one_le_div hp).mpr hpq
  have he := normalization_amplitude_ratio hp hq hNp
  change A^(peakRatio p q)=(q/p)^(1/(p+1))*N at he
  have hPowN : N≤A^(peakRatio p q) := by
    rw [he]
    exact le_mul_of_one_le_left hNp.le (Real.one_le_rpow hκ1 (by positivity))
  have hdef := ordered_core_center_defect Z B hBD hp hpq hb hboundary hξ hmax
  change N≤A^(peakRatio p q-1)*Z.u ξ+b at hdef
  have hfactor : A^(peakRatio p q-1)*A=A^(peakRatio p q) := by
    rw [←Real.rpow_add_one hAp.ne']
    congr 1
    ring
  have hnorm : 1-Z.u ξ/A≤1-N/(A^(peakRatio p q))+b/(A^(peakRatio p q)) := by
    apply (mul_le_mul_iff_right₀ hPow).mp
    simp only [mul_comm (A^(peakRatio p q))]
    have heq : (1-Z.u ξ/A)*A^(peakRatio p q)=A^(peakRatio p q)-A^(peakRatio p q-1)*Z.u ξ := by
      rw [←hfactor]
      field_simp
    rw [heq]
    have heq' : (1-N/(A^(peakRatio p q))+b/(A^(peakRatio p q)))*A^(peakRatio p q)=
        A^(peakRatio p q)-N+b := by field_simp
    rw [heq']
    linarith
  have hbnd : b/A^(peakRatio p q)≤2*b := by
    apply (div_le_iff₀ hPow).mpr
    have hh : (1:ℝ)/2≤A^(peakRatio p q) := hN.trans hPowN
    nlinarith
  have hratio : N/A^(peakRatio p q)=(q/p)^(-1/(p+1)) := by
    rw [he]
    have hn : -1/(p+1)=-(1/(p+1)) := by ring
    rw [hn,Real.rpow_neg (div_nonneg hq.le hp.le)]
    field_simp
  rw [hratio] at hnorm
  have hh := neg_abs_le ((q/p)^(-1/(p+1))-1)
  linarith

/-- Opposite exponent ordering, still centered at a maximum of v. -/
theorem reversed_core_pointwise_upper {D : Domain} {p q b : ℝ}
    (Z : Solution D p q) (B : Domain) (hBD : closure B.region⊆D.region)
    (hq : 0<q) (hqp : q≤p) (hb : 0≤b)
    (hboundary : ∀x∈frontier B.region,Z.u x≤b)
    {ξ : Plane} (hξ : ξ∈closure B.region) (hmax : IsMaxOn Z.v (closure B.region) ξ) :
    let A := (q/p)^(1/(q+1))*(Z.v ξ)^((p+1)/(q+1))
    ∀x∈closure B.region,Z.u x≤(q/p)^(-1/(q+1))*A+b := by
  dsimp only
  have hVc := Z.continuous_v.mono (hBD.trans subset_closure)
  have hN := Z.positive_v ξ (hBD hξ)
  have hpeak : peak B Z.v=Z.v ξ := by
    apply le_antisymm
    · obtain ⟨x,hx,he,_⟩ := peak_attained B hVc
      rw [←he]
      exact hmax hx
    · exact le_peak B hVc hξ
  intro x hx
  have hu := (local_peak_pointwise_comparison Z.exchange B hBD hq hqp hb hboundary x hx).2
  change Z.u x≤(peak B Z.v)^(peakRatio q p-1)*Z.v x+b at hu
  rw [hpeak] at hu
  have hv := mul_le_mul_of_nonneg_left (hmax hx) (Real.rpow_nonneg hN.le (peakRatio q p-1))
  have hfac : (Z.v ξ)^(peakRatio q p-1)*Z.v ξ=(Z.v ξ)^(peakRatio q p) := by
    rw [←Real.rpow_add_one hN.ne']
    congr 1
    ring
  rw [hfac] at hv
  rw [normalization_amplitude_inverse_factor (hq.trans_le hqp) hq hN]
  linarith

end PlanarArxiv.Multicore
