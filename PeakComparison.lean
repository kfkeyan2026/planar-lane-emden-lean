import LaplacianPower
import Mathlib.Tactic.FieldSimp

open Set InnerProductSpace DifferentialGeometry.Analysis

namespace PlanarPDE

theorem Solution.lower_power_comparison {D : Domain} {p q r c : ℝ}
    (s : Solution D p q) (hp : 0 < p) (hr : 1 ≤ r) (hc : 0 < c)
    (hcoeff : c^(p+1)*r = 1) (hexp : r-1+r*p = q) :
    ∀ x ∈ closure D.region, c*(s.u x)^r ≤ s.v x := by
  have hcpow : ContinuousOn (fun x => (s.u x)^r) (closure D.region) :=
    s.continuous_u.rpow_const (fun _ _ => Or.inr (by linarith))
  have hdiff (x) (hx : x ∈ D.region) :
      ContDiffAt ℝ 2 (fun y => (s.u y)^r) x :=
    (Real.contDiffAt_rpow_const_of_ne (s.positive_u x hx).ne').comp x (s.smooth_u x hx)
  have hbound := nonpos_of_laplacian_positive_on_positive D (f := fun y => c*(s.u y)^r-s.v y)
    ((continuousOn_const.mul hcpow).sub s.continuous_v)
    (fun x hx => (contDiffAt_const.mul (hdiff x hx)).sub (s.smooth_v x hx))
    (fun x hx => by simp [s.boundary_u x hx,s.boundary_v x hx,Real.zero_rpow (by linarith : r ≠ 0)])
    (fun x hx hpos => ?_)
  · intro x hx
    have h := hbound x hx
    linarith
  have hu := s.positive_u x hx
  have hv := s.positive_v x hx
  have hpow : (s.v x)^p < (c*(s.u x)^r)^p :=
    (Real.rpow_lt_rpow hv.le (by linarith) hp)
  have hfactor : 0 < c*r*(s.u x)^(r-1) := by positivity
  have hid : c*r*(s.u x)^(r-1)*(c*(s.u x)^r)^p = (s.u x)^q := by
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hu.le _),← Real.rpow_mul hu.le]
    calc
      c*r*(s.u x)^(r-1)*(c^p*(s.u x)^(r*p)) =
          (c^(p+1)*r)*((s.u x)^(r-1)*(s.u x)^(r*p)) := by
        rw [Real.rpow_add hc,Real.rpow_one]
        ring
      _ = (s.u x)^q := by rw [hcoeff,one_mul,← Real.rpow_add hu,hexp]
  have hstrict := mul_lt_mul_of_pos_left hpow hfactor
  rw [hid] at hstrict
  have hchain := laplacian_rpow_lower (s.smooth_u x hx) hu hr
  have hscale := mul_le_mul_of_nonneg_left hchain hc.le
  have hΔ : Laplacian.laplacian (fun y => c*(s.u y)^r - s.v y) x =
      c*Laplacian.laplacian (fun y => (s.u y)^r) x - Laplacian.laplacian s.v x := by
    change Laplacian.laplacian ((fun y => c • (s.u y)^r) - s.v) x = _
    rw [((hdiff x hx).const_smul c).laplacian_sub (s.smooth_v x hx)]
    change Laplacian.laplacian (c • (fun y => (s.u y)^r)) x - _ = _
    rw [laplacian_smul c (hdiff x hx)]
    rfl
  rw [hΔ]
  have heu := s.equation_u x hx
  have hev := s.equation_v x hx
  nlinarith

theorem Solution.upper_linear_comparison {D : Domain} {p q c : ℝ}
    (s : Solution D p q) (hp : 0 < p) (hpq : p ≤ q) (hc : 0 < c)
    (hcoeff : c^(p+1) = (peak D s.u)^(q-p)) :
    ∀ x ∈ closure D.region, s.v x ≤ c*s.u x := by
  have hbound := nonpos_of_laplacian_positive_on_positive D (f := fun y => s.v y-c*s.u y)
    (s.continuous_v.sub (continuousOn_const.mul s.continuous_u))
    (fun x hx => (s.smooth_v x hx).sub (contDiffAt_const.mul (s.smooth_u x hx)))
    (fun x hx => by simp [s.boundary_u x hx,s.boundary_v x hx])
    (fun x hx hpos => ?_)
  · intro x hx
    have h := hbound x hx
    linarith
  have hu := s.positive_u x hx
  have hv := s.positive_v x hx
  have hpow : (c*s.u x)^p < (s.v x)^p :=
    Real.rpow_lt_rpow (by positivity) (by linarith) hp
  have hmono := Real.rpow_le_rpow hu.le
    (le_peak D s.continuous_u (subset_closure hx)) (sub_nonneg.mpr hpq)
  have hpowu : (s.u x)^q ≤ c*(c*s.u x)^p := by
    calc
      (s.u x)^q = (s.u x)^p*(s.u x)^(q-p) := by
        rw [← Real.rpow_add hu]; congr 1; ring
      _ ≤ (s.u x)^p*(peak D s.u)^(q-p) :=
        mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hu.le _)
      _ = c*(c*s.u x)^p := by
        rw [← hcoeff,Real.rpow_add hc,Real.rpow_one,Real.mul_rpow hc.le hu.le]
        ring
  have hstrict := mul_lt_mul_of_pos_left hpow hc
  have hΔ : Laplacian.laplacian (fun y => s.v y-c*s.u y) x =
      Laplacian.laplacian s.v x-c*Laplacian.laplacian s.u x := by
    change Laplacian.laplacian (s.v-(fun y => c • s.u y)) x = _
    rw [(s.smooth_v x hx).laplacian_sub ((s.smooth_u x hx).const_smul c)]
    change _ - Laplacian.laplacian (c • s.u) x = _
    rw [laplacian_smul c (s.smooth_u x hx)]
    rfl
  rw [hΔ]
  have heu := s.equation_u x hx
  have hev := s.equation_v x hx
  nlinarith

noncomputable def peakRatio (p q : ℝ) : ℝ := (q+1)/(p+1)
noncomputable def lowerCoefficient (p q : ℝ) : ℝ := (peakRatio p q)^(-1/(p+1))

lemma peakRatio_ge_one {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : 1 ≤ peakRatio p q := by
  exact (one_le_div (by linarith : 0 < p+1)).2 (by linarith)

lemma lowerCoefficient_pos {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) : 0 < lowerCoefficient p q :=
  Real.rpow_pos_of_pos (by have := peakRatio_ge_one hp hpq; linarith) _

theorem Solution.peak_pointwise_comparison {D : Domain} {p q : ℝ}
    (s : Solution D p q) (hp : 0 < p) (hpq : p ≤ q) :
    ∀ x ∈ closure D.region,
      lowerCoefficient p q*(s.u x)^(peakRatio p q) ≤ s.v x ∧
      s.v x ≤ (peak D s.u)^(peakRatio p q-1)*s.u x := by
  have hr := peakRatio_ge_one hp hpq
  have hrpos : 0 < peakRatio p q := by linarith
  have hM := peak_pos D s.continuous_u s.positive_u
  have hden : p+1 ≠ 0 := by linarith
  have hcoeff : (lowerCoefficient p q)^(p+1)*peakRatio p q = 1 := by
    unfold lowerCoefficient
    rw [← Real.rpow_mul hrpos.le]
    have he : (-1/(p+1))*(p+1) = -1 := by field_simp
    rw [he,Real.rpow_neg_one,inv_mul_cancel₀ hrpos.ne']
  have hexp : peakRatio p q-1+peakRatio p q*p = q := by
    unfold peakRatio
    field_simp
    ring
  have hucoeff : ((peak D s.u)^(peakRatio p q-1))^(p+1) = (peak D s.u)^(q-p) := by
    rw [← Real.rpow_mul hM.le]
    congr 1
    unfold peakRatio
    field_simp
    ring
  intro x hx
  exact ⟨s.lower_power_comparison hp hr (lowerCoefficient_pos hp hpq) hcoeff hexp x hx,
    s.upper_linear_comparison hp hpq (Real.rpow_pos_of_pos hM _) hucoeff x hx⟩

theorem Solution.peak_power_sandwich {D : Domain} {p q : ℝ}
    (s : Solution D p q) (hp : 0 < p) (hpq : p ≤ q) :
    (peak D s.v)^(p+1) ≤ (peak D s.u)^(q+1) ∧
    (peak D s.u)^(q+1) ≤ peakRatio p q*(peak D s.v)^(p+1) := by
  have hM := peak_pos D s.continuous_u s.positive_u
  have hN := peak_pos D s.continuous_v s.positive_v
  have hr := peakRatio_ge_one hp hpq
  have hrpos : 0 < peakRatio p q := by linarith
  have hc := lowerCoefficient_pos hp hpq
  have hpp : 0 < p+1 := by linarith
  have hrpow : ((peak D s.u)^(peakRatio p q))^(p+1) = (peak D s.u)^(q+1) := by
    rw [← Real.rpow_mul hM.le]
    congr 1
    exact div_mul_cancel₀ (q+1) hpp.ne'
  have hcpow : (lowerCoefficient p q)^(p+1)*peakRatio p q = 1 := by
    unfold lowerCoefficient
    rw [← Real.rpow_mul hrpos.le]
    have he : (-1/(p+1))*(p+1) = -1 := by field_simp
    rw [he,Real.rpow_neg_one,inv_mul_cancel₀ hrpos.ne']
  obtain ⟨xu,hxu,hequ,_⟩ := peak_attained D s.continuous_u
  obtain ⟨xv,hxv,heqv,_⟩ := peak_attained D s.continuous_v
  have hl := (s.peak_pointwise_comparison hp hpq xu hxu).1
  rw [hequ] at hl
  have hl' := hl.trans (le_peak D s.continuous_v hxu)
  have hu := (s.peak_pointwise_comparison hp hpq xv hxv).2
  rw [heqv] at hu
  have hu' : peak D s.v ≤ (peak D s.u)^(peakRatio p q) := by
    calc
      peak D s.v ≤ (peak D s.u)^(peakRatio p q-1)*s.u xv := hu
      _ ≤ (peak D s.u)^(peakRatio p q-1)*peak D s.u :=
        mul_le_mul_of_nonneg_left (le_peak D s.continuous_u hxv) (Real.rpow_nonneg hM.le _)
      _ = (peak D s.u)^(peakRatio p q) := by
        rw [← Real.rpow_add_one hM.ne']; congr 1; ring
  constructor
  · have h := Real.rpow_le_rpow hN.le hu' hpp.le
    rwa [hrpow] at h
  · have h := Real.rpow_le_rpow (by positivity) hl' hpp.le
    rw [Real.mul_rpow hc.le (Real.rpow_nonneg hM.le _),hrpow] at h
    have hmul := mul_le_mul_of_nonneg_left h hrpos.le
    calc
      (peak D s.u)^(q+1) = peakRatio p q*((lowerCoefficient p q)^(p+1)*(peak D s.u)^(q+1)) := by
        rw [← mul_assoc,mul_comm (peakRatio p q),hcpow,one_mul]
      _ ≤ peakRatio p q*(peak D s.v)^(p+1) := hmul

end PlanarPDE

#print axioms PlanarPDE.Solution.lower_power_comparison
#print axioms PlanarPDE.Solution.upper_linear_comparison
#print axioms PlanarPDE.Solution.peak_pointwise_comparison
#print axioms PlanarPDE.Solution.peak_power_sandwich
