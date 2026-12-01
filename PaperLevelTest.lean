import PDEEnergyActualBounds
import DifferentialGeometry.Analysis.Integration.Integral.LocalIntegrationByParts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option autoImplicit false
noncomputable section
open Set Filter Metric MeasureTheory PlanarPDE DifferentialGeometry.Analysis
open scoped Topology ContDiff InnerProductSpace

namespace PlanarArxiv.LevelTest

def slope (n : ℕ) (s : ℝ) := Real.smoothTransition (((n:ℝ)+1)*s-1)
def cut (n : ℕ) (s : ℝ) := ∫ y in 0..s, slope n y

theorem slope_cont (n : ℕ) : Continuous (slope n) := by unfold slope; fun_prop
theorem slope_range (n : ℕ) (s : ℝ) : slope n s ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem slope_eventually {s : ℝ} (hs : 0<s) :
    ∀ᶠ n : ℕ in atTop, slope n s=1 := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/s)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply Real.smoothTransition.one_of_one_le
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have h := (div_lt_iff₀ hs).mp (hN.trans_le hn')
  linarith

theorem cut_deriv (n : ℕ) (s : ℝ) : HasDerivAt (cut n) (slope n s) s :=
  intervalIntegral.integral_hasDerivAt_right ((slope_cont n).intervalIntegrable _ _)
    (slope_cont n).stronglyMeasurable.stronglyMeasurableAtFilter (slope_cont n).continuousAt

theorem cut_C1 (n : ℕ) : ContDiff ℝ 1 (cut n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s=>(cut_deriv n s).differentiableAt,?_⟩
  simpa only [funext (fun s=>(cut_deriv n s).deriv)] using slope_cont n

theorem cut_zero (n : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/((n:ℝ)+1)) :
    cut n s=0 := by
  have hz : ∀ z∈Icc 0 s, slope n z=0 := by
    intro z hz
    apply Real.smoothTransition.zero_of_nonpos
    have h := (le_div_iff₀ (by positivity : 0<(n:ℝ)+1)).mp (hz.2.trans hs')
    linarith [mul_comm z ((n:ℝ)+1)]
  unfold cut
  rw [intervalIntegral.integral_congr (g:=fun _=>0) (by
    rw [uIcc_of_le hs]
    exact fun x hx=>hz x hx)]
  simp

theorem cut_range (n : ℕ) {s : ℝ} (hs : 0 ≤ s) : cut n s ∈ Icc 0 s := by
  refine ⟨intervalIntegral.integral_nonneg hs (fun x _=>(slope_range n x).1),?_⟩
  have h := intervalIntegral.integral_mono_on (μ:=volume) hs ((slope_cont n).intervalIntegrable _ _)
    (g:=fun _ : ℝ => (1:ℝ)) (continuous_const.intervalIntegrable _ _) (fun x _=>(slope_range n x).2)
  simpa [cut] using h

theorem cut_limit {s : ℝ} (hs : 0<s) : Tendsto (fun n=>cut n s) atTop (𝓝 s) := by
  let μ := volume.restrict (Ioc 0 s)
  have h := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=slope)
    (f:=fun _=>(1:ℝ)) (fun _=> (1:ℝ)) (fun n=>(slope_cont n).aestronglyMeasurable)
    (by dsimp [μ]; exact integrableOn_const (hs:=measure_Ioc_lt_top.ne))
    (by
      intro n
      exact Eventually.of_forall (fun x=>by
        simpa [Real.norm_eq_abs,abs_of_nonneg (slope_range n x).1] using (slope_range n x).2))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact tendsto_const_nhds.congr' ((slope_eventually hx.1).mono fun _ hn=>hn.symm))
  simpa [cut,intervalIntegral.integral_of_le hs.le,μ,max_eq_left hs.le] using h

def test (D : Domain) (v : Plane→ℝ) (n : ℕ) := D.region.indicator (fun x=>cut n (v x))

theorem test_compact (D : Domain) {v : Plane→ℝ} (hc : ContinuousOn v (closure D.region))
    (hz : EqOn v 0 (frontier D.region)) (hv : ∀x∈D.region,0<v x) (n : ℕ) :
    HasCompactSupport (test D v n) ∧ tsupport (test D v n) ⊆ D.region := by
  let e := 1/((n:ℝ)+1)
  let K := closure D.region ∩ v ⁻¹' Ici e
  have hK : IsCompact K := by
    let : CompactSpace (closure D.region) := isCompact_iff_compactSpace.mp D.compact
    have hclosed : IsClosed ((fun x : closure D.region => v x) ⁻¹' Ici e) :=
      isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp hc)
    convert hclosed.isCompact.image continuous_subtype_val using 1
    ext x
    simp [K,and_comm]
  have hinner : K ⊆ D.region := by
    intro x hx
    by_contra ho
    have h₀ : v x=0 := hz (mem_frontier_of_not_mem D hx.1 ho)
    have hle : e  ≤  v x := hx.2
    have he : 0<e := by dsimp [e]; positivity
    linarith
  have hsup : tsupport (test D v n) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hk
    apply hx
    by_cases h:x∈D.region
    · rw [test,indicator_of_mem h]
      exact cut_zero n (hv x h).le (le_of_not_ge (fun hh=>hk ⟨subset_closure h,hh⟩))
    · exact indicator_of_notMem h _
  exact ⟨hK.of_isClosed_subset (isClosed_tsupport _) hsup,hsup.trans hinner⟩

theorem test_C1 (D : Domain) {v : Plane→ℝ} (hc : ContinuousOn v (closure D.region))
    (hz : EqOn v 0 (frontier D.region)) (hv : ∀x∈D.region,0<v x)
    (hv1 : ContDiffOn ℝ 1 v D.region) (n:ℕ) : ContDiff ℝ 1 (test D v n) := by
  apply ContDiffOn.contDiff_of_tsupport_subset (s:=D.region) _ D.isOpen (test_compact D hc hz hv n).2
  exact ((cut_C1 n).comp_contDiffOn hv1).congr (fun x hx=>indicator_of_mem hx _)

theorem test_grad (D : Domain) {v : Plane→ℝ} (hv1 : ContDiffOn ℝ 1 v D.region)
    (n : ℕ) {x : Plane} (hx : x∈D.region) :
    DeGiorgi.smoothGradField (test D v n) x = slope n (v x) • DeGiorgi.smoothGradField v x := by
  have hnear : test D v n =ᶠ[𝓝 x] (fun y=>cut n (v y)) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hV := (hv1 x hx).contDiffAt (D.isOpen.mem_nhds hx)
  have hd := (cut_deriv n (v x)).comp_hasFDerivAt x (hV.differentiableAt one_ne_zero).hasFDerivAt
  ext i
  simp only [DeGiorgi.smoothGradField,PiLp.toLp_apply,PiLp.smul_apply,smul_eq_mul]
  rw [hnear.fderiv_eq]
  change fderiv ℝ (cut n ∘ v) x _=_
  rw [hd.fderiv]
  simp

end PlanarArxiv.LevelTest
