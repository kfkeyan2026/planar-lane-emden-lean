import DiskEndpointInnerHeightLaw
import DiskBoundedPeakBounds
import Mathlib.Topology.Sequences

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

def heightCoordinate (H : ℝ) : ℝ := H/Real.exp 1-Real.log H

theorem heightCoordinate_strictMono : StrictMonoOn heightCoordinate (Ici (Real.exp 1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (continuousOn_id.div_const (Real.exp 1) |>.sub
      (Real.continuousOn_log.mono fun x hx => ne_of_gt ((Real.exp_pos 1).trans_le hx)))
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := (Real.exp_pos 1).trans hx
  have hd : HasDerivAt heightCoordinate (1/Real.exp 1-1/x) x := by
    convert! ((hasDerivAt_id x).div_const (Real.exp 1)).sub
      (Real.hasDerivAt_log hx0.ne') using 1
    simp only [one_div]
  change 0 < deriv heightCoordinate x
  rw [hd.deriv]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (Real.exp_pos 1) hx)

theorem actual_height_peak_bounds (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop) :
    ∃c C:ℝ,0 < c ∧ 0 < C ∧ ∀ᶠn in atTop,
      c*(1+Real.log (exponentQ (z n))/exponentP (z n)) ≤ centerN (z n) ∧
      centerN (z n) ≤ C*(1+Real.log (exponentQ (z n))/exponentP (z n)) := by
  obtain ⟨c,C,hc,hcC,hbound⟩ := PlanarPDE.DiskAllPath.actual_disk_uniform_peak_bounds
  refine ⟨c,C,hc,hc.trans hcC,?_⟩
  filter_upwards [hp.eventually_ge_atTop 2,hr.eventually_ge_atTop 1] with n hpn hrn
  have hp0 : 0 < exponentP (z n) := zero_lt_one.trans (z n).2.1
  have hord : exponentP (z n) ≤ exponentQ (z n) := by
    simpa only [one_mul] using (le_div_iff₀ hp0).mp hrn
  have hh := (hbound _ _ hpn hord (selectedSolution (z n))).2
  simpa only [selectedSolution,selectedPlaneV,norm_zero,centerN] using hh

private theorem height_cluster_identification (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {L H:ℝ} (hL : Tendsto (fun n => Real.log (exponentQ (z n))/exponentP (z n)) atTop (𝓝 L))
    (hN : Tendsto (fun n => centerN (z n)) atTop (𝓝 H)) :
    Real.exp 1 ≤ H ∧ heightCoordinate H=L := by
  have hH : Real.exp 1 ≤ H := by
    apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hN
      ((actual_centerN_eventually_lower z hp hq hr hc).mono fun _ hn => hn.le)
  have hH0 : 0 < H := (Real.exp_pos 1).trans_le hH
  have hmass := (actual_central_endpoint_inputs z hp hq hr).2.2.1
  have hcalc := ((hN.const_mul 2).div hmass (by positivity : (2:ℝ)*Real.exp 1 ≠ 0)).sub hL
  have hcalc' := hcalc.sub ((Real.continuousAt_log hH0.ne').tendsto.comp hN)
  have heq := tendsto_nhds_unique (actual_height_error_tendsto z hp hq hr) hcalc'
  change (0:ℝ)=2*H/(2*Real.exp 1)-L-Real.log H at heq
  refine ⟨hH,?_⟩
  unfold heightCoordinate
  have hs : 2*H/(2*Real.exp 1)=H/Real.exp 1 := by field_simp
  rw [hs] at heq
  linarith

/-- Every finite logarithmic exponent scale determines one height at
least e, and the actual peaks converge to that height on the whole path. -/
theorem actual_finite_logarithmic_height (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {L:ℝ} (hL : Tendsto (fun n => Real.log (exponentQ (z n))/exponentP (z n)) atTop (𝓝 L)) :
    0 ≤ L ∧ ∃H:ℝ,Real.exp 1 ≤ H ∧ heightCoordinate H=L ∧
      Tendsto (fun n => centerN (z n)) atTop (𝓝 H) ∧
      ∀H':ℝ,Real.exp 1 ≤ H' → heightCoordinate H'=L → H'=H := by
  have hL0 : 0 ≤ L := le_of_tendsto_of_tendsto tendsto_const_nhds hL (Eventually.of_forall fun n =>
    div_nonneg (Real.log_nonneg (z n).2.2.le) (zero_lt_one.trans (z n).2.1).le)
  obtain ⟨c,C,_hc,hC,hbound⟩ := actual_height_peak_bounds z hp hr
  have he1 : (1:ℝ)<Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hb : ∀ᶠn in atTop,centerN (z n) ∈ Icc (1:ℝ) (C*(L+2)) := by
    filter_upwards [hbound,hL.eventually (gt_mem_nhds (lt_add_one L)),
      actual_centerN_eventually_lower z hp hq hr he1] with n hn hLn hNn
    exact ⟨hNn.le,hn.2.trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)⟩
  obtain ⟨N,hNb⟩ := eventually_atTop.1 hb
  have hb' (n:ℕ) : centerN (z (n+N)) ∈ Icc (1:ℝ) (C*(L+2)) := hNb _ (Nat.le_add_left _ _)
  obtain ⟨H,_hHI,j,hj,hNj⟩ := isCompact_Icc.tendsto_subseq hb'
  let k := fun n => j n+N
  have hkt : Tendsto k atTop atTop := (tendsto_add_atTop_nat N).comp hj.tendsto_atTop
  have hNH : Tendsto (fun n => centerN (z (k n))) atTop (𝓝 H) := hNj
  obtain ⟨hHe,hHL⟩ := height_cluster_identification (z ∘ k) (hp.comp hkt) (hq.comp hkt)
    (hr.comp hkt) (hL.comp hkt) hNH
  have huniq (H':ℝ) (hH'e:Real.exp 1 ≤ H') (hH'L:heightCoordinate H'=L) : H'=H :=
    heightCoordinate_strictMono.injOn hH'e hHe (hH'L.trans hHL.symm)
  refine ⟨hL0,H,hHe,hHL,?_,huniq⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε,hε,hbad⟩ := hnot
  choose j' hj' hb' using hbad
  let j0 := fun n => j' (n+N)
  have hj0 : Tendsto j0 atTop atTop := tendsto_atTop_mono
    (fun n => (Nat.le_add_right n N).trans (hj' (n+N))) tendsto_id
  have hc0 (n:ℕ) : centerN (z (j0 n)) ∈ Icc (1:ℝ) (C*(L+2)) :=
    hNb _ ((Nat.le_add_left N n).trans (hj' (n+N)))
  obtain ⟨H',_hH'I,j1,hj1,hNj1⟩ := isCompact_Icc.tendsto_subseq hc0
  let k1 := j0 ∘ j1
  have hk1 : Tendsto k1 atTop atTop := hj0.comp hj1.tendsto_atTop
  obtain ⟨hH'e,hH'L⟩ := height_cluster_identification (z ∘ k1) (hp.comp hk1) (hq.comp hk1)
    (hr.comp hk1) (hL.comp hk1) hNj1
  have hEq := huniq H' hH'e hH'L
  rw [hEq] at hNj1
  have hevent : ∀ᶠn in atTop,dist (centerN (z (j0 (j1 n)))) H < ε :=
    hNj1.eventually (Metric.ball_mem_nhds H hε)
  obtain ⟨n,hn⟩ := hevent.exists
  exact (not_lt_of_ge (hb' (j1 n+N))) hn

/-- If the logarithmic exponent scale diverges, the exact height identity
and the true lower peak bound give the sharp slope e. -/
theorem actual_infinite_logarithmic_height (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    (hL : Tendsto (fun n => Real.log (exponentQ (z n))/exponentP (z n)) atTop atTop) :
    Tendsto (fun n => centerN (z n)) atTop atTop ∧
      Tendsto (fun n => centerN (z n)/(Real.log (exponentQ (z n))/exponentP (z n)))
        atTop (𝓝 (Real.exp 1)) := by
  obtain ⟨c,C,hc,_hC,hbound⟩ := actual_height_peak_bounds z hp hr
  have hN : Tendsto (fun n => centerN (z n)) atTop atTop :=
    tendsto_atTop_mono' atTop (hbound.mono fun _ hn => hn.1)
      ((tendsto_atTop_add_const_left atTop (1:ℝ) hL).const_mul_atTop hc)
  have hlog : Tendsto (fun n => Real.log (centerN (z n))/centerN (z n)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hN
  have herr : Tendsto (fun n => heightError (z n)/centerN (z n)) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
      (actual_height_error_tendsto z hp hq hr).mul (tendsto_inv_atTop_zero.comp hN)
  have hmass := (actual_central_endpoint_inputs z hp hq hr).2.2.1
  have hmain : Tendsto (fun n => 2/(exponentP (z n)*physicalMassB (z n))-
      Real.log (centerN (z n))/centerN (z n)-heightError (z n)/centerN (z n))
      atTop (𝓝 (1/Real.exp 1)) := by
    convert! ((tendsto_const_nhds (x:=(2:ℝ))).div hmass (by positivity)).sub hlog |>.sub herr using 1
    field_simp
    ring
  have hquot : Tendsto (fun n => (Real.log (exponentQ (z n))/exponentP (z n))/centerN (z n))
      atTop (𝓝 (1/Real.exp 1)) := by
    apply hmain.congr'
    exact Eventually.of_forall fun n => by
      have hN0 := (centers_pos (z n)).2.ne'
      unfold heightError
      field_simp
      ring
  refine ⟨hN,?_⟩
  have hinv := hquot.inv₀ (by positivity : 1/Real.exp 1 ≠ 0)
  simpa only [inv_div,one_div,inv_inv] using hinv

end DiskEndpointInner
