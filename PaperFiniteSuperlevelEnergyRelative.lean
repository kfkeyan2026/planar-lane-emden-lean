import PaperFiniteSuperlevelSourceBudget

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open scoped Topology
namespace PlanarArxiv.Concentration

/-- Both true source masses are bounded relative to the true energy for
all large exponents, even when their harmonic-scale energy is unbounded. -/
theorem solution_source_energy_relative_budget (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) (p q:ℕ→ℝ)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) :
    ∃c:ℝ,0<c ∧ ∀ᶠn in atTop,
      c≤P (p n) (q n)*solutionEnergy (Z n) ∧
      (∫x in D.region,((Z n).v x)^(p n))≤3*solutionEnergy (Z n) ∧
      (∫x in D.region,((Z n).u x)^(q n))≤3*solutionEnergy (Z n) := by
  obtain ⟨c,hc,hlower⟩:=solution_scaled_energy_eventually_lower D hg hconn p q hpt hqt Z
  have hpdec:= (exponent_mul_small_power_tendsto_zero hpt
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)).const_mul (2*volume.real D.region)
  have hqdec:= (exponent_mul_small_power_tendsto_zero hqt
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)).const_mul (2*volume.real D.region)
  simp only [mul_zero] at hpdec hqdec
  refine ⟨c,hc,?_⟩
  filter_upwards [hlower,hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2,
    hpdec.eventually (gt_mem_nhds hc),hqdec.eventually (gt_mem_nhds hc)]
    with n hn hp hq hpd hqd
  have hp0:0<p n:=by linarith
  have hq0:0<q n:=by linarith
  have hP:0<P (p n) (q n):=(harmonic_exponent_normalization hp hq).1
  have hPp:P (p n) (q n)≤2*p n:=
    (harmonic_le_twice_minimum hp0 hq0).trans (by gcongr; exact min_le_left _ _)
  have hPq:P (p n) (q n)≤2*q n:=
    (harmonic_le_twice_minimum hp0 hq0).trans (by gcongr; exact min_le_right _ _)
  have htail (b:ℝ) (hPb:P (p n) (q n)≤2*b)
      (hb:2*volume.real D.region*(b*(1/2:ℝ)^b)<c) :
      volume.real D.region*(1/2:ℝ)^b ≤ solutionEnergy (Z n) := by
    apply (mul_le_mul_iff_right₀ hP).mp
    calc
      _≤(2*b)*(volume.real D.region*(1/2:ℝ)^b):=
        mul_le_mul_of_nonneg_right hPb (by positivity)
      _=2*volume.real D.region*(b*(1/2:ℝ)^b):=by ring
      _≤c:=hb.le
      _≤_:=hn
  have hs:=solution_source_split_energy D (by linarith : 1<p n) (by linarith : 1<q n) (Z n)
  have hpTail:=htail (p n) hPp hpd
  have hqTail:=htail (q n) hPq hqd
  exact ⟨hn,by linarith [hs.1],by linarith [hs.2]⟩

theorem solution_inverse_energy_exponent_budget (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) (p q:ℕ→ℝ)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) :
    ∃C:ℝ,0<C ∧ ∀ᶠn in atTop,0<solutionEnergy (Z n) ∧
      (solutionEnergy (Z n))⁻¹≤C*p n ∧ (solutionEnergy (Z n))⁻¹≤C*q n := by
  obtain ⟨c,hc,hlower⟩:=solution_scaled_energy_eventually_lower D hg hconn p q hpt hqt Z
  refine ⟨2/c,by positivity,?_⟩
  filter_upwards [hlower,hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2] with n hn hp hq
  have hP:0<P (p n) (q n):=(harmonic_exponent_normalization hp hq).1
  have hE:0<solutionEnergy (Z n):=by
    by_contra h
    have hmul:=mul_nonpos_of_nonneg_of_nonpos hP.le (le_of_not_gt h)
    linarith
  have hi:(solutionEnergy (Z n))⁻¹≤P (p n) (q n)/c:=by
    have hh:1/solutionEnergy (Z n)≤P (p n) (q n)/c:=
      (div_le_div_iff₀ hE hc).mpr (by simpa only [one_mul] using hn)
    simpa only [one_div] using hh
  have hm:=harmonic_le_twice_minimum (by linarith : 0<p n) (by linarith : 0<q n)
  refine ⟨hE,hi.trans ?_,hi.trans ?_⟩
  · calc
      _≤(2*p n)/c:=div_le_div_of_nonneg_right (hm.trans (by gcongr; exact min_le_left _ _)) hc.le
      _=(2/c)*p n:=by ring
  · calc
      _≤(2*q n)/c:=div_le_div_of_nonneg_right (hm.trans (by gcongr; exact min_le_right _ _)) hc.le
      _=(2/c)*q n:=by ring

end PlanarArxiv.Concentration
