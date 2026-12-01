import PaperIdentificationEntirePotential
import PaperIdentificationRadialSlope
import FinitePowerLogGrowth
import NonlinearProfilePlanarJets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarArxiv.LogInverse RadialPower RadialShooting PlanarRadial
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The entire finite-power radial IVP has the same centered Green
representation as the physical blow-up. Its harmonic remainder is removed
using the true radial equation and the proved source decay. -/
theorem finite_radial_centered_potential {p q s m C:ℝ}
    (sol:PowerSolution p q s) (hp:1 < p) (hq:1 < q)
    (hm:2 < m) (hC:0 ≤ C)
    (hdec:∀r≥0,powerSource p (sol.v r)+powerSource q (sol.u r) ≤ C*(1+r)^(-m)) :
    (∀y:Plane,sol.u ‖y‖-s=bridgePotential (fun z=>powerSource p (sol.v ‖z‖)) y) ∧
    (∀y:Plane,sol.v ‖y‖=bridgePotential (fun z=>powerSource q (sol.u ‖z‖)) y) := by
  obtain ⟨⟨Mu,hMu⟩,⟨Mv,hMv⟩⟩ := NonlinearFixedPoint.finitePower_source_quadratic sol hp hq
  have hu : ContDiff ℝ 2 (fun y:Plane=>sol.u ‖y‖) := sol.equation_u.radial_contDiff_two sol.initial_du hMu
  have hv : ContDiff ℝ 2 (fun y:Plane=>sol.v ‖y‖) := sol.equation_v.radial_contDiff_two sol.initial_dv hMv
  have hf : Continuous (fun z:Plane=>powerSource p (sol.v ‖z‖)) := by
    have h : ContinuousOn (fun z:Plane=>powerSource p (sol.v ‖z‖)) univ :=
      sol.negative_equation_u.continuous_source.comp continuous_norm.continuousOn
      (fun z _=>norm_nonneg z)
    exact continuousOn_univ.mp h
  have hg : Continuous (fun z:Plane=>powerSource q (sol.u ‖z‖)) := by
    have h : ContinuousOn (fun z:Plane=>powerSource q (sol.u ‖z‖)) univ :=
      sol.negative_equation_v.continuous_source.comp continuous_norm.continuousOn
      (fun z _=>norm_nonneg z)
    exact continuousOn_univ.mp h
  have hfu (z:Plane) : |powerSource p (sol.v ‖z‖)| ≤ C*(1+‖z‖)^(-m) := by
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    exact (le_add_of_nonneg_right (powerSource_nonneg _ _)).trans (hdec ‖z‖ (norm_nonneg z))
  have hgv (z:Plane) : |powerSource q (sol.u ‖z‖)| ≤ C*(1+‖z‖)^(-m) := by
    rw [abs_of_nonneg (powerSource_nonneg _ _)]
    exact (le_add_of_nonneg_left (powerSource_nonneg _ _)).trans (hdec ‖z‖ (norm_nonneg z))
  let W : ℝ := ∫t in Ioi 0,radialSourceWeight t*(C*(1+t)^(-m))
  have hW : 0 ≤ W := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    exact mul_nonneg (radialSourceWeight_nonneg ht0.le)
      (mul_nonneg hC (Real.rpow_nonneg (by linarith) _))
  have hwi := radial_source_decay_integrable hm hC
  have hweight (z:Plane) : radialLogWeight ‖z‖ ≤ 2*ell z := by
    have hz := norm_nonneg z
    have hl := Real.log_le_log (by positivity : (0:ℝ)<2+‖z‖)
      (show 2+‖z‖ ≤ 2*(1+‖z‖) by linarith)
    rw [Real.log_mul (by norm_num) (by positivity)] at hl
    have hl2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have hl1 := Real.log_nonneg (show (1:ℝ)≤1+‖z‖ by linarith)
    dsimp [radialLogWeight,ell]
    linarith
  have hcu : ∃A:ℝ,0 ≤ A ∧ ∀z:Plane,|sol.u ‖z‖| ≤ A*ell z := by
    refine ⟨2*(|s|+W),by positivity,?_⟩
    intro z
    have h := sol.equation_u.log_growth_of_majorant (g:=fun t=>C*(1+t)^(-m))
      (fun t ht=>by positivity) hwi (fun t ht=>by
        rw [abs_neg,abs_of_nonneg (powerSource_nonneg _ _)]
        exact (le_add_of_nonneg_right (powerSource_nonneg _ _)).trans (hdec t ht.le)) (norm_nonneg z)
    have hh : |sol.u ‖z‖| ≤ (|s|+W)*radialLogWeight ‖z‖ := by
      simpa only [sol.initial_u,W] using h
    calc
      _ ≤ (|s|+W)*radialLogWeight ‖z‖ := hh
      _ ≤ (|s|+W)*(2*ell z) := mul_le_mul_of_nonneg_left (hweight z) (by positivity)
      _ = _ := by ring
  have hcv : ∃A:ℝ,0 ≤ A ∧ ∀z:Plane,|sol.v ‖z‖| ≤ A*ell z := by
    refine ⟨2*W,by positivity,?_⟩
    intro z
    have h := sol.equation_v.log_growth_of_majorant (g:=fun t=>C*(1+t)^(-m))
      (fun t ht=>by positivity) hwi (fun t ht=>by
        rw [abs_neg,abs_of_nonneg (powerSource_nonneg _ _)]
        exact (le_add_of_nonneg_left (powerSource_nonneg _ _)).trans (hdec t ht.le)) (norm_nonneg z)
    have hh : |sol.v ‖z‖| ≤ W*radialLogWeight ‖z‖ := by
      simpa only [sol.initial_v,abs_zero,zero_add,W] using h
    calc
      _ ≤ W*radialLogWeight ‖z‖ := hh
      _ ≤ W*(2*ell z) := mul_le_mul_of_nonneg_left (hweight z) hW
      _ = _ := by ring
  have hpu := entire_log_growth_centered_representation hu hf hm hC hfu (fun z=>by
    have h := sol.equation_u.radial_laplacian sol.initial_du hMu z
    linarith) hcu
  have hpv := entire_log_growth_centered_representation hv hg hm hC hgv (fun z=>by
    have h := sol.equation_v.radial_laplacian sol.initial_dv hMv z
    linarith) hcv
  simpa only [norm_zero,sol.initial_u,sol.initial_v,sub_zero] using And.intro hpu hpv

theorem actual_radial_source_decay {p q s:ℕ→ℝ} (hpt:Tendsto p atTop atTop)
    (hp:∀n,1<p n) (_hq:∀n,1<q n) {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hm:2 < m)
    (hratio:∀n,q n/p n∈Icc k₀ k₁) (hs:∀ᶠn in atTop,s n∈Icc l u)
    (sol:∀n,PowerSolution (p n) (q n) (s n)) :
    ∃C>0,∀ᶠn in atTop,∀r≥0,
      powerSource (p n) ((sol n).v r)+powerSource (q n) ((sol n).u r) ≤ C*(1+r)^(-m) := by
  obtain ⟨P,C,_hP,hC,hbound⟩ := hJ.uniform_shifted_argument_decay hk₀ hm 0 (H:=0) le_rfl
  refine ⟨C,hC,?_⟩
  filter_upwards [hpt.eventually_ge_atTop P,hs] with n hn hs r hr
  have hh := hbound (p n) (q n/p n) (s n) hn (hratio n) hs
  have he : q n/p n*p n=q n := div_mul_cancel₀ _ (ne_of_gt (lt_trans zero_lt_one (hp n)))
  rw [he] at hh
  have hb := hh.2.2.2.2.2.2 (sol n) 0 le_rfl r hr 0 0 (by simp) (by simp)
  simpa only [iteratedDeriv_zero,add_zero,abs_of_nonneg (powerSource_nonneg _ _)] using hb

end PlanarArxiv.Multicore
