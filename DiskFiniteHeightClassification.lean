import DiskPrescribedHeightOriginalStatement
import DiskAllPathMassCompact
import Mathlib.Topology.Sequences

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter
open scoped Topology
namespace PlanarPDE.DiskFiniteHeight
open DiskAllPath RadialPower.DiskCompactRatio

def AllowedPair (M N : ℝ) : Prop :=
  (∃κ:ℝ,0 < κ ∧ M=Real.exp (1/(1+κ)) ∧ N=Real.exp (κ/(1+κ))) ∨
  (M=1 ∧ Real.exp 1 ≤ N) ∨ (Real.exp 1 ≤ M ∧ N=1)

private def withSecond {p q q':ℝ} (h:q=q') (S:Solution unitDisk p q) :
    Solution unitDisk p q' := h ▸ S
private theorem withSecond_u {p q q':ℝ} (h:q=q') (S:Solution unitDisk p q) :
    (withSecond h S).u=S.u := by subst q'; rfl
private theorem withSecond_v {p q q':ℝ} (h:q=q') (S:Solution unitDisk p q) :
    (withSecond h S).v=S.v := by subst q'; rfl

/-- True compact-ratio maximum limits of the original solution path. -/
theorem actual_positive_ratio_peak_limits (p q:ℕ→ℝ)
    (hp:∀n,0 < p n) (hpt:Tendsto p atTop atTop) {κ:ℝ} (hκ:0 < κ)
    (hr:Tendsto (fun n=>q n/p n) atTop (𝓝 κ))
    (S:∀n,Solution unitDisk (p n) (q n)) :
    Tendsto (fun n=>(S n).u 0) atTop (𝓝 (Real.exp (1/(1+κ)))) ∧
    Tendsto (fun n=>(S n).v 0) atTop (𝓝 (Real.exp (κ/(1+κ)))) := by
  let k := fun n=>q n/p n
  have hqe (n:ℕ) : k n*p n=q n := div_mul_cancel₀ _ (hp n).ne'
  let T := fun n=>withSecond (hqe n).symm (S n)
  let e : Plane := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he : ‖e‖=1 := by simp [e]
  have herr := actual_compact_ratio_error_tendsto p k hpt hκ hr T he
  have hu : Tendsto (fun n=>(T n).u 0-Real.exp (1/(1+k n))) atTop (𝓝 (0:ℝ)) := by
    apply squeeze_zero_norm (fun n=>?_) herr
    simp only [Real.norm_eq_abs]
    unfold compactRatioError
    linarith only [abs_nonneg ((T n).v 0-Real.exp (k n/(1+k n))),
      abs_nonneg (p n*PlanarRadial.radialMass (fun r=>(PlanarRadial.rayProfile (T n).v e r)^(p n)) 1-
        RadialPower.Matching.radialB (k n)*Real.exp (1/(1+k n))),
      abs_nonneg (p n*PlanarRadial.radialMass (fun r=>(PlanarRadial.rayProfile (T n).u e r)^(k n*p n)) 1-
        RadialPower.Matching.radialB (k n)*Real.exp (k n/(1+k n)))]
  have hv : Tendsto (fun n=>(T n).v 0-Real.exp (k n/(1+k n))) atTop (𝓝 (0:ℝ)) := by
    apply squeeze_zero_norm (fun n=>?_) herr
    simp only [Real.norm_eq_abs]
    unfold compactRatioError
    linarith only [abs_nonneg ((T n).u 0-Real.exp (1/(1+k n))),
      abs_nonneg (p n*PlanarRadial.radialMass (fun r=>(PlanarRadial.rayProfile (T n).v e r)^(p n)) 1-
        RadialPower.Matching.radialB (k n)*Real.exp (1/(1+k n))),
      abs_nonneg (p n*PlanarRadial.radialMass (fun r=>(PlanarRadial.rayProfile (T n).u e r)^(k n*p n)) 1-
        RadialPower.Matching.radialB (k n)*Real.exp (k n/(1+k n)))]
  have hd : 1+κ ≠ 0 := by positivity
  have hden := hr.const_add 1
  have hAi : Tendsto (fun n=>1/(1+k n)) atTop (𝓝 (1/(1+κ))) :=
    (tendsto_const_nhds (x:=(1:ℝ))).div hden hd
  have hBi : Tendsto (fun n=>k n/(1+k n)) atTop (𝓝 (κ/(1+κ))) := hr.div hden hd
  have hA := Real.continuous_exp.continuousAt.tendsto.comp hAi
  have hB := Real.continuous_exp.continuousAt.tendsto.comp hBi
  constructor
  · simpa only [Function.comp_def,T,withSecond_u,sub_add_cancel,zero_add] using hu.add hA
  · simpa only [Function.comp_def,T,withSecond_v,sub_add_cancel,zero_add] using hv.add hB

theorem actual_endpoint_finite_peaks (p q:ℕ→ℝ)
    (hp:∀n,2 ≤ p n) (hq:∀n,2 ≤ q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (S:∀n,Solution unitDisk (p n) (q n))
    (hr:Tendsto (fun n=>q n/p n) atTop atTop)
    {M N:ℝ} (hM:Tendsto (fun n=>(S n).u 0) atTop (𝓝 M))
    (hN:Tendsto (fun n=>(S n).v 0) atTop (𝓝 N)) : M=1 ∧ Real.exp 1 ≤ N := by
  have hgen := GeneralEndpointSource.original_general_domain_endpoint_source_coefficients
    unitDisk disk_C4_graph p q hpt hqt S (actual_disk_energy_limit p q hpt hqt S)
    diskOrigin (actual_disk_energy_concentration_germ p q hpt hqt S)
    (by change dist (0:Plane) 0 < 1; simp) hr
  have hru (n:ℕ) := DiskAllPositive.actual_disk_radial (S n)
    (by linarith [hp n]) (by linarith [hq n])
  have heu (n:ℕ) : peak unitDisk (S n).u=(S n).u 0 := (S n).disk_peak_at_center_u (hru n).1 (hru n).2
  have hev (n:ℕ) : peak unitDisk (S n).v=(S n).v 0 := (S n).disk_peak_at_center_v (hru n).1 (hru n).2
  refine ⟨tendsto_nhds_unique hM (by simpa only [heu] using hgen.small_peak),?_⟩
  have hlim : (Real.exp 1:EReal) ≤ liminf (fun n=>((S n).v 0:EReal)) atTop := by
    simpa only [hev] using hgen.masses.large_peak
  rw [(EReal.tendsto_coe.mpr hN).liminf_eq] at hlim
  exact EReal.coe_le_coe_iff.mp hlim

theorem actual_finite_peaks_classification_above_two (p q:ℕ→ℝ)
    (hp:∀n,2 ≤ p n) (hq:∀n,2 ≤ q n)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (S:∀n,Solution unitDisk (p n) (q n))
    {M N:ℝ} (hM:Tendsto (fun n=>(S n).u 0) atTop (𝓝 M))
    (hN:Tendsto (fun n=>(S n).v 0) atTop (𝓝 N)) : AllowedPair M N := by
  have hp0 (n:ℕ) : 0 < p n := by linarith [hp n]
  have hq0 (n:ℕ) : 0 < q n := by linarith [hq n]
  let t := fun n=>q n/(p n+q n)
  have htm (n:ℕ) : t n∈Icc (0:ℝ) 1 :=
    ⟨(div_pos (hq0 n) (add_pos (hp0 n) (hq0 n))).le,
      (div_le_one (add_pos (hp0 n) (hq0 n))).mpr (by linarith [hp0 n])⟩
  obtain ⟨b,hb,j,hj,ht⟩ := isCompact_Icc.tendsto_subseq htm
  have hrat (n:ℕ) : t n/(1-t n)=q n/p n := by
    dsimp only [t]
    field_simp [(hp0 n).ne',(add_pos (hp0 n) (hq0 n)).ne']
    ring
  have hinv (n:ℕ) : (1-t n)/t n=p n/q n := by
    dsimp only [t]
    field_simp [(hq0 n).ne',(add_pos (hp0 n) (hq0 n)).ne']
    ring
  by_cases hb1 : b=1
  · have hi : Tendsto (fun n=>p (j n)/q (j n)) atTop (𝓝 (0:ℝ)) := by
      have hh := ((tendsto_const_nhds (x:=(1:ℝ))).sub ht).div ht (by simp [hb1] : b≠0)
      change Tendsto (fun n=>(1-t (j n))/t (j n)) atTop (𝓝 ((1-b)/b)) at hh
      simpa only [hb1,sub_self,zero_div,hinv] using hh
    have hr := inverse_ratio_tendsto_atTop_of_ratio_zero
      (hqt.comp hj.tendsto_atTop) (hpt.comp hj.tendsto_atTop) hi
    exact Or.inr (Or.inl (actual_endpoint_finite_peaks (p ∘ j) (q ∘ j)
      (fun n=>hp (j n)) (fun n=>hq (j n)) (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop)
      (fun n=>S (j n)) hr (hM.comp hj.tendsto_atTop) (hN.comp hj.tendsto_atTop)))
  · have hbL : b < 1 := lt_of_le_of_ne hb.2 hb1
    have hr : Tendsto (fun n=>q (j n)/p (j n)) atTop (𝓝 (b/(1-b))) := by
      have hh := ht.div ((tendsto_const_nhds (x:=(1:ℝ))).sub ht) (sub_pos.mpr hbL).ne'
      change Tendsto (fun n=>t (j n)/(1-t (j n))) atTop (𝓝 (b/(1-b))) at hh
      simpa only [hrat] using hh
    by_cases hb0 : b=0
    · have hz : Tendsto (fun n=>q (j n)/p (j n)) atTop (𝓝 (0:ℝ)) := by
        simpa only [hb0,zero_div] using hr
      have hi := inverse_ratio_tendsto_atTop_of_ratio_zero
        (hpt.comp hj.tendsto_atTop) (hqt.comp hj.tendsto_atTop) hz
      have hh := actual_endpoint_finite_peaks (q ∘ j) (p ∘ j)
        (fun n=>hq (j n)) (fun n=>hp (j n)) (hqt.comp hj.tendsto_atTop) (hpt.comp hj.tendsto_atTop)
        (fun n=>(S (j n)).exchange) hi (hN.comp hj.tendsto_atTop) (hM.comp hj.tendsto_atTop)
      exact Or.inr (Or.inr ⟨hh.2,hh.1⟩)
    · have hk : 0 < b/(1-b) := div_pos (lt_of_le_of_ne hb.1 (Ne.symm hb0)) (sub_pos.mpr hbL)
      have hh := actual_positive_ratio_peak_limits (p ∘ j) (q ∘ j) (fun n=>hp0 (j n))
        (hpt.comp hj.tendsto_atTop) hk hr (fun n=>S (j n))
      exact Or.inl ⟨b/(1-b),hk,tendsto_nhds_unique (hM.comp hj.tendsto_atTop) hh.1,
        tendsto_nhds_unique (hN.comp hj.tendsto_atTop) hh.2⟩

/-- Classification on the original unrestricted real exponent path.
Only a finite shift is used, with the original peak limits preserved. -/
theorem actual_finite_peaks_classification (p q:ℕ→ℝ)
    (hp:Tendsto p atTop atTop) (hq:Tendsto q atTop atTop)
    (S:∀n,Solution unitDisk (p n) (q n))
    {M N:ℝ} (hM:Tendsto (fun n=>(S n).u 0) atTop (𝓝 M))
    (hN:Tendsto (fun n=>(S n).v 0) atTop (𝓝 N)) : AllowedPair M N := by
  obtain ⟨K,hK⟩ := CommonConcentration.eventual_exponents_above_two hp hq
  have hs := tendsto_add_atTop_nat K
  exact actual_finite_peaks_classification_above_two (fun n=>p (n+K)) (fun n=>q (n+K))
    (fun n=>(hK _ (Nat.le_add_left K n)).1) (fun n=>(hK _ (Nat.le_add_left K n)).2)
    (hp.comp hs) (hq.comp hs) (fun n=>S (n+K)) (hM.comp hs) (hN.comp hs)

end PlanarPDE.DiskFiniteHeight
