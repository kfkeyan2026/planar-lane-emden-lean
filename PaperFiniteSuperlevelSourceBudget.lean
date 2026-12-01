import PaperMinimumEnergy
import PaperSourceCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration PlanarPDE.LeastEnergy PlanarPDE.LeastEnergy.Actual
open scoped Topology ENNReal
namespace PlanarArxiv.Concentration

theorem power_source_split_half {x b:ℝ} (hx:0≤x) (hb:0≤b) :
    x^b≤2*x^(b+1)+(1/2:ℝ)^b := by
  by_cases hsmall:x≤1/2
  · exact (Real.rpow_le_rpow hx hsmall hb).trans
      (by linarith [Real.rpow_nonneg hx (b+1)])
  · have hx0:0<x:=by linarith
    rw [Real.rpow_add hx0,Real.rpow_one]
    nlinarith [Real.rpow_nonneg hx b,Real.rpow_nonneg (by norm_num : (0:ℝ)≤1/2) b]

theorem exponent_mul_small_power_tendsto_zero {p:ℕ→ℝ}
    (hp:Tendsto p atTop atTop) {b:ℝ} (hb:0<b) (hb1:b<1) :
    Tendsto (fun n=>p n*b^(p n)) atTop (𝓝 0) := by
  have hc:0 < -Real.log b:=neg_pos.mpr (Real.log_neg hb hb1)
  have h:=(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-Real.log b) hc).comp hp
  convert h using 1
  funext n
  simp only [Function.comp_apply,Real.rpow_one,Real.rpow_def_of_pos hb,neg_neg]

/-- A positive lower harmonic-scale energy bound holds for every positive
solution sequence, without assuming an upper energy bound. -/
theorem solution_scaled_energy_eventually_lower (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (hconn:IsPreconnected D.region) (p q:ℕ→ℝ)
    (hpt:Tendsto p atTop atTop) (hqt:Tendsto q atTop atTop)
    (Z:∀n,Solution D (p n) (q n)) :
    ∃c:ℝ,0<c ∧ ∀ᶠn in atTop,c≤P (p n) (q n)*solutionEnergy (Z n) := by
  have hm:=minimumEnergy_scaled_tendsto D hg hconn p q hpt hqt
  have ha:0<atomMass:=by unfold atomMass; positivity
  refine ⟨atomMass/2,by positivity,?_⟩
  filter_upwards [hm.eventually (lt_mem_nhds (by linarith : atomMass/2<atomMass)),
    hpt.eventually_ge_atTop 2,hqt.eventually_ge_atTop 2] with n hn hp hq
  have hP:0≤P (p n) (q n):=(harmonic_exponent_normalization hp hq).1.le
  exact hn.le.trans (mul_le_mul_of_nonneg_left
    (minimumEnergy_le_solution D hg hconn hp hq (Z n)) hP)

/-- Splitting at height one half gives an energy-relative source budget
with an exponentially small error, before any energy upper bound. -/
theorem solution_source_split_energy (D:Domain) {p q:ℝ}
    (hp:1<p) (hq:1<q) (Z:Solution D p q) :
    (∫x in D.region,(Z.v x)^p)≤2*solutionEnergy Z+volume.real D.region*(1/2:ℝ)^p ∧
    (∫x in D.region,(Z.u x)^q)≤2*solutionEnergy Z+volume.real D.region*(1/2:ℝ)^q := by
  have hs {w:PlanarPDE.Plane→ℝ} (hw:ContinuousOn w (closure D.region))
      (hw0:∀x∈D.region,0≤w x) {b:ℝ} (hb:0≤b) :
      (∫x in D.region,(w x)^b)≤2*(∫x in D.region,(w x)^(b+1))+
        volume.real D.region*(1/2:ℝ)^b := by
    have hi:IntegrableOn (fun x=>(w x)^b) D.region:=
      ((hw.rpow_const (fun _ _=>Or.inr hb)).integrableOn_compact D.compact).mono_set subset_closure
    have hj:IntegrableOn (fun x=>(w x)^(b+1)) D.region:=
      ((hw.rpow_const (fun _ _=>Or.inr (by linarith))).integrableOn_compact D.compact).mono_set subset_closure
    have hc:IntegrableOn (fun _ : PlanarPDE.Plane=>(1/2:ℝ)^b) D.region:=
      integrableOn_const ((D.compact.isBounded.subset subset_closure).measure_lt_top.ne)
    have hh:=integral_mono_ae hi ((hj.const_mul 2).add hc) (by
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      exact power_source_split_half (hw0 x hx) hb)
    change (∫x in D.region,(w x)^b)≤
      ∫x in D.region,2*(w x)^(b+1)+(1/2:ℝ)^b at hh
    rw [integral_add (hj.const_mul 2) hc,integral_const_mul,setIntegral_const,smul_eq_mul] at hh
    exact hh
  obtain ⟨_,hv,hu⟩:=LevelTest.solution_energy D hp hq Z
  change solutionEnergy Z=(∫x in D.region,(Z.v x)^(p+1)) at hv
  rw [←hv] at hu
  constructor
  · simpa only [←hv] using hs Z.continuous_v (fun x hx=>(Z.positive_v x hx).le) (by linarith : 0≤p)
  · simpa only [←hu] using hs Z.continuous_u (fun x hx=>(Z.positive_u x hx).le) (by linarith : 0≤q)

end PlanarArxiv.Concentration
