import OwnMassGreenLinearEnergy

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology ENNReal
namespace PlanarPDE.OwnMassGreen
open CommonConcentration AllPathSourceRobin NormalizedBoundary LeastEnergy.Actual
open RadialPower.ProjectionBoundaryRegularity.ClassicalBridge

/-- A genuine interior cutoff is one on a ball about the pole and is
separated from the entire prescribed compact observation set. -/
theorem pole_cutoff_separated_compact (D : Domain) {a : Plane} (ha : a∈D.region)
    {K : Set Plane} (hK : IsCompact K) (haK : a∉K) :
    ∃r>0,∃χ : Plane→ℝ,Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ⊆D.region ∧
      Disjoint K (tsupport χ) ∧ (∀x,0≤χ x ∧ χ x≤1) ∧
      (∀x∈closedBall a r,χ x=1) := by
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp
    ((D.isOpen.inter hK.isClosed.isOpen_compl).mem_nhds ⟨ha,haK⟩)
  have hsub : closedBall a (s/2)⊆D.region\K :=
    (closedBall_subset_ball (half_lt_self hs)).trans hball
  obtain ⟨χ,hone,hcompact,hsupport,hvalues⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_closedBall a (s/2))
      (D.isOpen.inter hK.isClosed.isOpen_compl) hsub
  exact ⟨s/2,half_pos hs,χ,χ.continuous,hcompact,hsupport.trans sdiff_subset,
    disjoint_left.mpr (fun x hx ht=>(hsupport ht).2 hx),hvalues,hone⟩

/-- The original nonlinear source probabilities have a genuinely vanishing
L-infinity remainder outside a pole cutoff chosen for any compact set.
The same original path is retained under arbitrary exponent reorderings. -/
theorem actual_offpole_source_remainders (D : Domain)
    (hg : ∀x∈frontier D.region,C4GraphBoundaryAt D.region x)
    (p q : ℕ→ℝ) (hp : ∀n,2≤p n) (hq : ∀n,2≤q n)
    (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    (Z : ∀n,Solution D (p n) (q n))
    (hEt : Tendsto (fun n=>(2*p n*q n/(p n+q n))*solutionEnergy (Z n))
      atTop (𝓝 (8*Real.pi*Real.exp 1))) (a : closure D.region)
    (hV : Tendsto (fun n=>domainPowerClosureProbability D (Z n).v
      (Z n).continuous_v (Z n).positive_v (p n+1) (by linarith [hp n]))
      atTop (𝓝 (diracProba a)))
    (hU : Tendsto (fun n=>domainPowerClosureProbability D (Z n).u
      (Z n).continuous_u (Z n).positive_u (q n+1) (by linarith [hq n]))
      atTop (𝓝 (diracProba a))) (ha : (a:Plane)∈D.region)
    {K : Set Plane} (hK : IsCompact K) (haK : (a:Plane)∉K) :
    ∃χ : Plane→ℝ,Continuous χ ∧ HasCompactSupport χ ∧ tsupport χ⊆D.region ∧
      Disjoint K (tsupport χ) ∧ χ a=1 ∧
      ∃M : ℕ→ℝ,(∀n,0≤M n) ∧ Tendsto M atTop (𝓝 0) ∧
      ∀ᶠn in atTop,∀x∈D.region,
        |(1-χ x)*((Z n).v x)^(p n)/(∫y in D.region,((Z n).v y)^(p n))|≤M n ∧
        |(1-χ x)*((Z n).u x)^(q n)/(∫y in D.region,((Z n).u y)^(q n))|≤M n := by
  obtain ⟨r,hr,χ,hχ,hcompact,hsupport,hsep,hvalues,hone⟩ := pole_cutoff_separated_compact D ha hK haK
  obtain ⟨A,hA,hbound⟩ := actual_components_offpole_linear_energy D hg p q hp hq hpt hqt Z hEt a hV hU r hr
  obtain ⟨c,_B,hc,_hB,hmass⟩ := actual_source_mass_comparison_all_indices D hg p q hp hq hpt hqt Z hEt
  let E := fun n=>solutionEnergy (Z n)
  have hE (n : ℕ) : 0<E n := (actual_normalized_energy_source D hg (hp n) (hq n) (Z n)).1
  have hEz : Tendsto E atTop (𝓝 0) := actual_path_energy_tendsto_zero hp hq hpt hqt hEt
  let M := fun n=>A^2*E n/c
  have hM0 (n : ℕ) : 0≤M n := div_nonneg (mul_nonneg (sq_nonneg A) (hE n).le) hc.le
  have hMz : Tendsto M atTop (𝓝 0) := by simpa only [mul_zero,zero_div] using (hEz.const_mul (A^2)).div_const c
  have hsmall : ∀ᶠn in atTop,A*E n≤1 := by
    have ht := hEz.const_mul A
    simp only [mul_zero] at ht
    exact (ht.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).mono (fun _ h=>h.le)
  refine ⟨χ,hχ,hcompact,hsupport,hsep,hone a (mem_closedBall_self hr.le),M,hM0,hMz,?_⟩
  filter_upwards [hbound,hsmall] with n hn hsn x hx
  by_cases hxr : r≤dist x (a:Plane)
  · have hb := hn x (subset_closure hx) hxr
    have hvb : (Z n).v x≤A*E n := (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans hb)
    have hub : (Z n).u x≤A*E n := (le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans hb)
    have hVb := power_density_of_linear_smallness ((Z n).positive_v x hx).le (hE n) hA.le hc (hp n) hvb (hmass n).1 hsn
    have hUb := power_density_of_linear_smallness ((Z n).positive_u x hx).le (hE n) hA.le hc (hq n) hub (hmass n).2.1 hsn
    have hα : 0<(∫y in D.region,((Z n).v y)^(p n)) := (mul_pos hc (hE n)).trans_le (hmass n).1
    have hβ : 0<(∫y in D.region,((Z n).u y)^(q n)) := (mul_pos hc (hE n)).trans_le (hmass n).2.1
    have hscale : 0≤1-χ x ∧ 1-χ x≤1 := ⟨sub_nonneg.mpr (hvalues x).2,by linarith [(hvalues x).1]⟩
    constructor
    · rw [mul_div_assoc,abs_of_nonneg (mul_nonneg hscale.1 (div_nonneg (Real.rpow_nonneg ((Z n).positive_v x hx).le _) hα.le))]
      exact (mul_le_mul_of_nonneg_right hscale.2 (div_nonneg (Real.rpow_nonneg ((Z n).positive_v x hx).le _) hα.le)).trans
        (by simpa only [one_mul] using hVb)
    · rw [mul_div_assoc,abs_of_nonneg (mul_nonneg hscale.1 (div_nonneg (Real.rpow_nonneg ((Z n).positive_u x hx).le _) hβ.le))]
      exact (mul_le_mul_of_nonneg_right hscale.2 (div_nonneg (Real.rpow_nonneg ((Z n).positive_u x hx).le _) hβ.le)).trans
        (by simpa only [one_mul] using hUb)
  · have he : χ x=1 := hone x ((lt_of_not_ge hxr).le)
    rw [he]
    simpa only [sub_self,zero_mul,zero_div,abs_zero] using And.intro (hM0 n) (hM0 n)

end PlanarPDE.OwnMassGreen
