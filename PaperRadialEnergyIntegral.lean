import PaperRadialEnergyShape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open RadialPower RadialShooting PlanarRadial

theorem radial_energy_comparison {p q s m C K:ℝ}(a:PowerSolution p q s)
    (hq:0<q)(hm:2 < m)(hC:0≤C)(hK:0≤K)
    (hs:∀r≥0,powerSource q (a.u r)≤C*(1+r)^(-m))
    (hu:∀r≥0,|a.u r|≤K*radialLogWeight r):
    Integrable (fun y:PlanarPDE.Plane=>normalizedEnergySource q (a.u ‖y‖)) ∧
    |radialEnergy a-2*Real.pi*massB a|≤
      (C*K/q)*(∫y:PlanarPDE.Plane,radialEnergyKernel m y):=by
  have huc:Continuous (fun y:PlanarPDE.Plane=>a.u ‖y‖):=
    continuousOn_univ.mp (a.equation_u.continuous.comp continuous_norm.continuousOn
      (fun y _=>norm_nonneg y))
  have hsc:Continuous (fun y:PlanarPDE.Plane=>powerSource q (a.u ‖y‖)):=
    (powerSource_continuous hq).comp huc
  have hec:Continuous (fun y:PlanarPDE.Plane=>normalizedEnergySource q (a.u ‖y‖)):=
    (normalizedEnergySource_continuous hq).comp huc
  have hsbound(y:PlanarPDE.Plane):‖powerSource q (a.u ‖y‖)‖≤C*radialEnergyKernel m y:=by
    rw [Real.norm_eq_abs,abs_of_nonneg (powerSource_nonneg _ _)]
    apply (hs ‖y‖ (norm_nonneg y)).trans
    dsimp [radialEnergyKernel]
    nlinarith [mul_le_mul_of_nonneg_left (radialLogWeight_one_le (norm_nonneg y))
      (show 0≤C*(1+‖y‖)^(-m) by positivity)]
  have hi:Integrable (fun y:PlanarPDE.Plane=>powerSource q (a.u ‖y‖)):=
    ((radialEnergyKernel_integrable hm).const_mul C).mono' hsc.aestronglyMeasurable
      (Eventually.of_forall hsbound)
  have hbe(y:PlanarPDE.Plane):‖normalizedEnergySource q (a.u ‖y‖)‖≤
      (1+|s|/q)*powerSource q (a.u ‖y‖):=by
    rw [Real.norm_eq_abs]
    apply normalizedEnergySource_bound hq
    apply max_le
    · have h:=((a.central_bounds ‖y‖ (norm_nonneg y)).1).trans (le_abs_self s)
      exact add_le_add le_rfl (div_le_div_of_nonneg_right h hq.le)
    · positivity
  have hie:Integrable (fun y:PlanarPDE.Plane=>normalizedEnergySource q (a.u ‖y‖)):=
    (hi.const_mul (1+|s|/q)).mono' hec.aestronglyMeasurable (Eventually.of_forall hbe)
  have hd(y:PlanarPDE.Plane):
      |normalizedEnergySource q (a.u ‖y‖)-powerSource q (a.u ‖y‖)|≤
      (C*K/q)*radialEnergyKernel m y:=by
    have hlog:0≤radialLogWeight ‖y‖:=(radialLogWeight_pos (norm_nonneg y)).le
    rw [normalizedEnergySource_source_difference hq]
    calc
      _≤(K*radialLogWeight ‖y‖/q)*(C*(1+‖y‖)^(-m)):=by
        exact mul_le_mul (div_le_div_of_nonneg_right (hu ‖y‖ (norm_nonneg y)) hq.le)
          (hs ‖y‖ (norm_nonneg y)) (powerSource_nonneg _ _) (by positivity)
      _= _:=by dsimp [radialEnergyKernel]; ring
  refine ⟨hie,?_⟩
  have hmass:(∫y:PlanarPDE.Plane,powerSource q (a.u ‖y‖))=2*Real.pi*massB a:=
    entire_plane_radial_integral (fun r=>powerSource q (a.u r))
  rw [radialEnergy,←hmass,←integral_sub hie hi]
  apply abs_integral_le_integral_abs.trans
  calc
    _≤∫y:PlanarPDE.Plane,(C*K/q)*radialEnergyKernel m y:=
      integral_mono (hie.sub hi).abs ((radialEnergyKernel_integrable hm).const_mul _) hd
    _= _:=integral_const_mul _ _

theorem uniform_radial_energy_source_rate {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)(hk₀:0<k₀)(hm:2 < m):
    ∃P C:ℝ,0<P ∧0<C ∧∀p≥P,∀κ∈Icc k₀ k₁,∀s∈Icc l u,
      ∀a:PowerSolution p (κ*p) s,
      Integrable (fun y:PlanarPDE.Plane=>normalizedEnergySource (κ*p) (a.u ‖y‖)) ∧
      |radialEnergy a-2*Real.pi*massB a|≤C/p:=by
  obtain ⟨P,B,K,hP,hB,hK,hb⟩:=hJ.uniform_bounds hk₀ hm
  let I:ℝ:=∫y:PlanarPDE.Plane,radialEnergyKernel m y
  have hI:0≤I:=integral_nonneg (radialEnergyKernel_nonnegative m)
  refine ⟨P,1+B*K*I/k₀,hP,by positivity,?_⟩
  intro p hp κ hκ s hs a
  have H:=hb p κ s hp hκ hs
  have hp0:0<p:=by linarith [H.1]
  have hq0:0<κ*p:=by linarith [H.2.1]
  have hsrc(r:ℝ)(hr:0≤r):powerSource (κ*p) (a.u r)≤B*(1+r)^(-m):=
    (le_add_of_nonneg_left (powerSource_nonneg p (a.v r))).trans (H.2.2.2 a r hr).1
  have hu(r:ℝ)(hr:0≤r):|a.u r|≤K*radialLogWeight r:=
    (le_add_of_nonneg_right (abs_nonneg _)).trans (H.2.2.2 a r hr).2
  obtain ⟨hi,he⟩:=radial_energy_comparison a hq0 hm hB.le hK.le hsrc hu
  refine ⟨hi,he.trans ?_⟩
  change (B*K/(κ*p))*I≤(1+B*K*I/k₀)/p
  calc
    _=(B*K*I)/(κ*p):=by ring
    _≤(B*K*I)/(k₀*p):=div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hκ.1 hp0.le)
    _=(B*K*I/k₀)/p:=by ring
    _≤ _:=div_le_div_of_nonneg_right (by linarith) hp0.le

theorem uniform_radial_energy_shape_lipschitz {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)(hk₀:0<k₀)(hm:2 < m):
    ∃P C:ℝ,0<P ∧0<C ∧∀p≥P,∀κ∈Icc k₀ k₁,
      ∀pf:∀s,PowerSolution p (κ*p) s,∀s∈Icc l u,∀t∈Icc l u,
      |radialEnergy (pf s)-radialEnergy (pf t)|≤C*|s-t|:=by
  obtain ⟨P₁,C,hP₁,hC,hd⟩:=uniform_radial_energy_density_shape hJ hk₀ hm
  obtain ⟨P₂,B,_hP₂,_hB,hi⟩:=uniform_radial_energy_source_rate hJ hk₀ hm
  let I:ℝ:=∫y:PlanarPDE.Plane,radialEnergyKernel m y
  have hI:0≤I:=integral_nonneg (radialEnergyKernel_nonnegative m)
  refine ⟨max P₁ P₂,C*(1+I),(by linarith [le_max_left P₁ P₂]),by positivity,?_⟩
  intro p hp κ hκ pf s hs t ht
  have his:=(hi p ((le_max_right _ _).trans hp) κ hκ s hs (pf s)).1
  have hit:=(hi p ((le_max_right _ _).trans hp) κ hκ t ht (pf t)).1
  rw [radialEnergy,radialEnergy,←integral_sub his hit]
  apply abs_integral_le_integral_abs.trans
  calc
    _≤∫y:PlanarPDE.Plane,C*radialEnergyKernel m y*|s-t|:=by
      apply integral_mono (his.sub hit).abs
        (((radialEnergyKernel_integrable hm).const_mul C).mul_const |s-t|)
      exact hd p ((le_max_left _ _).trans hp) κ hκ pf s hs t ht
    _=C*I*|s-t|:=by rw [integral_mul_const,integral_const_mul]
    _≤C*(1+I)*|s-t|:=mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)

end PlanarArxiv.Multicore
