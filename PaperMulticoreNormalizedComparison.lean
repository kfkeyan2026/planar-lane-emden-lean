import PaperMulticoreLocalComparison
import PaperMulticoreActualScale

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE

theorem normalization_amplitude_power {p q N : ℝ} (hp : 0<p) (hq : 0<q) (hN : 0<N) :
    ((q/p)^(1/(q+1))*N^((p+1)/(q+1)))^(q+1)=(q/p)*N^(p+1) := by
  have hqp := div_pos hq hp
  rw [Real.mul_rpow (Real.rpow_nonneg hqp.le _) (Real.rpow_nonneg hN.le _),
    ←Real.rpow_mul hqp.le,←Real.rpow_mul hN.le,
    div_mul_cancel₀ _ (by linarith : q+1≠0),div_mul_cancel₀ _ (by linarith : q+1≠0),Real.rpow_one]

/-- The lower power comparison gives a pointwise power inequality; the
right side is the value of v at the same physical point. -/
theorem ordered_lower_power_inequality {D : Domain} {p q : ℝ}
    (Z : Solution D p q) (hp : 0<p) (hpq : p≤q)
    {x : Plane} (hx : x∈closure D.region) :
    (Z.u x)^(q+1)≤peakRatio p q*(Z.v x)^(p+1) := by
  have hr := peakRatio_ge_one hp hpq
  have hrpos : 0<peakRatio p q := by linarith
  have hc := lowerCoefficient_pos hp hpq
  have hu := nonneg_on_closure D Z.positive_u Z.boundary_u hx
  have hp1 : 0<p+1 := by linarith
  have hh := Real.rpow_le_rpow (by positivity : 0≤lowerCoefficient p q*(Z.u x)^(peakRatio p q))
    ((Z.peak_pointwise_comparison hp hpq x hx).1) hp1.le
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hu _),←Real.rpow_mul hu,
    show peakRatio p q*(p+1)=q+1 from div_mul_cancel₀ _ hp1.ne'] at hh
  have hcPow : (lowerCoefficient p q)^(p+1)*peakRatio p q=1 := by
    unfold lowerCoefficient
    rw [←Real.rpow_mul hrpos.le]
    have he : (-1/(p+1))*(p+1)=(-1:ℝ) := by field_simp
    rw [he,Real.rpow_neg_one,inv_mul_cancel₀ hrpos.ne']
  have hmul := mul_le_mul_of_nonneg_left hh hrpos.le
  nlinarith [Real.rpow_nonneg hu (q+1)]

/-- In the ordering p≤q the original amplitude A actually bounds u
throughout the local core, without an asymptotic comparison premise. -/
theorem ordered_core_u_le_amplitude {D : Domain} {p q N : ℝ}
    (Z : Solution D p q) (hp : 0<p) (hpq : p≤q) (hN : 0<N)
    {x : Plane} (hx : x∈closure D.region) (hv : Z.v x≤N) :
    Z.u x≤(q/p)^(1/(q+1))*N^((p+1)/(q+1)) := by
  have hq := hp.trans_le hpq
  have hu := nonneg_on_closure D Z.positive_u Z.boundary_u hx
  have hv0 := nonneg_on_closure D Z.positive_v Z.boundary_v hx
  have hrκ : peakRatio p q≤q/p := by
    unfold peakRatio
    apply (div_le_div_iff₀ (by linarith : 0<p+1) hp).mpr
    nlinarith
  apply (Real.rpow_le_rpow_iff hu (by positivity) (show 0<q+1 by linarith)).mp
  rw [normalization_amplitude_power hp hq hN]
  calc
    _ ≤ peakRatio p q*(Z.v x)^(p+1) := ordered_lower_power_inequality Z hp hpq hx
    _ ≤ (q/p)*N^(p+1) := mul_le_mul hrκ
      (Real.rpow_le_rpow hv0 hv (by linarith)) (Real.rpow_nonneg hv0 _) (by positivity)

/-- In the opposite ordering, at the same chosen v maximum the actual
u value lies above A. The center is not exchanged. -/
theorem reversed_center_amplitude_le_u {D : Domain} {p q : ℝ}
    (Z : Solution D p q) (hq : 0<q) (hqp : q≤p)
    {ξ : Plane} (hξ : ξ∈D.region) :
    (q/p)^(1/(q+1))*(Z.v ξ)^((p+1)/(q+1))≤Z.u ξ := by
  have hp := hq.trans_le hqp
  have hu := Z.positive_u ξ hξ
  have hv := Z.positive_v ξ hξ
  have hh := ordered_lower_power_inequality Z.exchange hq hqp (subset_closure hξ)
  have hrκ : (q/p)*peakRatio q p≤1 := by
    unfold peakRatio
    have hh' : q*(p+1)≤p*(q+1) := by nlinarith
    have he : (q/p)*((p+1)/(q+1))=(q*(p+1))/(p*(q+1)) := by
      field_simp
    rw [he]
    exact (div_le_one (mul_pos hp (by linarith : 0<q+1))).mpr hh'
  apply (Real.rpow_le_rpow_iff (by positivity) hu.le (show 0<q+1 by linarith)).mp
  rw [normalization_amplitude_power hp hq hv]
  have hm := mul_le_mul_of_nonneg_left hh (div_pos hq hp).le
  have hn := mul_le_mul_of_nonneg_right hrκ (Real.rpow_nonneg hu.le (q+1))
  change (q/p)*(Z.v ξ)^(p+1)≤(q/p)*(peakRatio q p*(Z.u ξ)^(q+1)) at hm
  nlinarith

/-- The upper local comparison gives the center defect in the ordered
case with its actual physical boundary error. -/
theorem ordered_core_center_defect {D : Domain} {p q b : ℝ}
    (Z : Solution D p q) (B : Domain) (hBD : closure B.region⊆D.region)
    (hp : 0<p) (hpq : p≤q) (hb : 0≤b)
    (hboundary : ∀x∈frontier B.region,Z.v x≤b)
    {ξ : Plane} (hξ : ξ∈closure B.region) (hmax : IsMaxOn Z.v (closure B.region) ξ) :
    let N := Z.v ξ
    let A := (q/p)^(1/(q+1))*N^((p+1)/(q+1))
    N≤A^(peakRatio p q-1)*Z.u ξ+b := by
  dsimp only
  have hN := Z.positive_v ξ (hBD hξ)
  have hUc := Z.continuous_u.mono (hBD.trans subset_closure)
  have hM : peak B Z.u≤(q/p)^(1/(q+1))*(Z.v ξ)^((p+1)/(q+1)) := by
    obtain ⟨x,hx,he,_⟩ := peak_attained B hUc
    rw [←he]
    exact ordered_core_u_le_amplitude Z hp hpq hN (subset_closure (hBD hx)) (hmax hx)
  have hup := (local_peak_pointwise_comparison Z B hBD hp hpq hb hboundary ξ hξ).2
  have hMp := peak_pos B hUc (fun x hx=>Z.positive_u x (hBD (subset_closure hx)))
  have hr := peakRatio_ge_one hp hpq
  have hm := Real.rpow_le_rpow hMp.le hM (by linarith : 0≤peakRatio p q-1)
  have hh := mul_le_mul_of_nonneg_right hm (Z.positive_u ξ (hBD hξ)).le
  linarith

end PlanarArxiv.Multicore
