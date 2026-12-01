import PaperRadialEnergyDensity
import FiniteExpansionUniformFamily
import RadialDecayKernel
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower RadialShooting PlanarRadial

def radialEnergyKernel (m:ℝ) (y:PlanarPDE.Plane):ℝ :=
  radialLogWeight ‖y‖*(1+‖y‖)^(-m)

theorem radialEnergyKernel_nonnegative (m:ℝ) (y:PlanarPDE.Plane):
    0≤radialEnergyKernel m y:=by
  exact mul_nonneg (radialLogWeight_pos (norm_nonneg y)).le (Real.rpow_nonneg (by positivity) _)

theorem radialLogWeight_one_le {r:ℝ}(hr:0≤r):1≤radialLogWeight r:=by
  have hh:=Real.log_nonneg (show 1≤2+r by linarith)
  dsimp [radialLogWeight]
  linarith

theorem radialEnergyKernel_integrable {m:ℝ}(hm:2 < m):Integrable (radialEnergyKernel m):=by
  unfold radialEnergyKernel
  apply (entire_plane_radial_integrable_iff (fun r=>radialLogWeight r*(1+r)^(-m))).mpr
  have hc:ContinuousOn (fun r:ℝ=>r*(radialLogWeight r*(1+r)^(-m))) (Ici 0):=by
    apply continuousOn_id.mul (radialLogWeight_continuousOn.mul ?_)
    exact (continuousOn_const.add continuousOn_id).rpow_const (fun r hr=>Or.inl (by
      change 0≤r at hr
      dsimp
      linarith))
  apply (radial_decay_kernel_integrable hm).mono'
    ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr0:0≤r:=hr.le
  have hl:0≤radialLogWeight r:=(radialLogWeight_pos hr0).le
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤r*(radialLogWeight r*(1+r)^(-m)))]
  have hw:r≤radialSourceWeight r:=by
    exact le_add_of_nonneg_right (abs_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hl)
    (Real.rpow_nonneg (show 0≤1+r by linarith) (-m))]

theorem normalizedEnergySource_factor_actual {q:ℝ}(hq:0<q)(t:ℝ):
    normalizedEnergySource q t=(1+t/q)*powerSource q t:=by
  rw [normalizedEnergySource_factor hq]
  by_cases h:0≤1+t/q
  · rw [max_eq_left h]
  · have hz:powerSource q t=0:=by
      rw [powerSource,max_eq_right (le_of_not_ge h),Real.zero_rpow hq.ne']
    rw [hz,mul_zero,mul_zero]

theorem normalizedEnergySource_source_difference {q:ℝ}(hq:0<q)(t:ℝ):
    |normalizedEnergySource q t-powerSource q t|=
      (|t|/q)*powerSource q t:=by
  rw [normalizedEnergySource_factor_actual hq]
  have hh:(1+t/q)*powerSource q t-powerSource q t=(t/q)*powerSource q t:=by ring
  rw [hh,abs_mul,abs_div,abs_of_pos hq,abs_of_nonneg (powerSource_nonneg _ _)]

theorem uniform_radial_energy_density_shape {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)(hk₀:0<k₀)(hm:2 < m):
    ∃P C:ℝ,1<P ∧0<C ∧∀p≥P,∀κ∈Icc k₀ k₁,
      ∀pf:∀s,PowerSolution p (κ*p) s,∀s∈Icc l u,∀t∈Icc l u,
      ∀y:PlanarPDE.Plane,
      |normalizedEnergySource (κ*p) ((pf s).u ‖y‖)-
        normalizedEnergySource (κ*p) ((pf t).u ‖y‖)|
      ≤C*radialEnergyKernel m y*|s-t|:=by
  obtain ⟨P₁,C,hP₁,hC,hshape⟩:=uniform_radial_profile_shape_lipschitz hJ hk₀
  obtain ⟨P₂,B,K,_hP₂,hB,_hK,hbounds⟩:=hJ.uniform_bounds hk₀ hm
  refine ⟨max P₁ P₂,2*B*C,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p hp κ hκ pf s hs t ht y
  have Hs:=hbounds p κ s ((le_max_right _ _).trans hp) hκ hs
  have Ht:=hbounds p κ t ((le_max_right _ _).trans hp) hκ ht
  have hbs:=((le_add_of_nonneg_left (powerSource_nonneg p ((pf s).v ‖y‖))).trans
    (Hs.2.2.2 (pf s) ‖y‖ (norm_nonneg y)).1)
  have hbt:=((le_add_of_nonneg_left (powerSource_nonneg p ((pf t).v ‖y‖))).trans
    (Ht.2.2.2 (pf t) ‖y‖ (norm_nonneg y)).1)
  have hl:=hshape p ((le_max_left _ _).trans hp) κ hκ pf s hs t ht ‖y‖ (norm_nonneg y)
  calc
    _≤2*(B*(1+‖y‖)^(-m))*|(pf s).u ‖y‖-(pf t).u ‖y‖|:=
      normalizedEnergySource_sub_bound Hs.2.1 (by positivity) _ _ hbs hbt
    _≤2*(B*(1+‖y‖)^(-m))*(C*radialLogWeight ‖y‖*|s-t|):=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _= _:=by dsimp [radialEnergyKernel]; ring

end PlanarArxiv.Multicore
