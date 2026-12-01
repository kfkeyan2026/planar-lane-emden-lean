import PaperIdentificationExteriorSources
import PaperIdentificationCoreAssembly

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology BigOperators
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.NormalizedBoundary
local notation "Plane" => PlanarPDE.Plane

theorem finite_core_integral_partition {ι : Type*} (Ω : Set Plane)
    {f : Plane→ℝ} (hf : IntegrableOn f Ω) (F : Finset ι) (ξ : ι→Plane) (R : ℝ)
    (hinside : ∀i∈F,ball (ξ i) R⊆Ω)
    (hsep : ∀i∈F,∀j∈F,i≠j→Disjoint (ball (ξ i) R) (ball (ξ j) R)) :
    (∫z in Ω,f z)=(∑i∈F,∫z in ball (ξ i) R,f z)+
      ∫z in Ω\⋃i∈F,ball (ξ i) R,f z := by
  classical
  have hU : (⋃i∈F,ball (ξ i) R)⊆Ω := by
    intro z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp hz
    obtain ⟨hiF,hz⟩:=mem_iUnion.mp hi
    exact hinside i hiF hz
  have hUm : MeasurableSet (⋃i∈F,ball (ξ i) R) :=
    Finset.measurableSet_biUnion F (fun i _=>measurableSet_ball)
  have hsum:=integral_biUnion_finset F (fun i _=>measurableSet_ball)
    (fun i hi j hj hij=>hsep i hi j hj hij) (fun i hi=>hf.mono_set (hinside i hi))
  have hs:=integral_inter_add_sdiff (s:=Ω) (t:=⋃i∈F,ball (ξ i) R) hUm hf
  rw [inter_eq_right.mpr hU,hsum] at hs
  exact hs.symm

/-- The physical p-weighted energy outside the actual moving cores is
smaller than every prescribed exponential, using ordinary source decay. -/
theorem EnergyAtoms.moving_exterior_energy_decay {D : Domain} {p q : ℕ→ℝ}
    {hp : ∀n,0<p n} {hq : ∀n,0<q n} {Z : ∀n,Solution D (p n) (q n)}
    (A : EnergyAtoms D p q hp hq Z) (hpt : Tendsto p atTop atTop) (hqt : Tendsto q atTop atTop)
    {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hratio : ∀n,q n/p n∈Icc k₀ k₁)
    (ξ : closure D.region→ℕ→Plane) (hξ : ∀a∈A.points,Tendsto (ξ a) atTop (𝓝 (a:Plane)))
    {r : ℝ} (hr : 0<r) :
    ∃C>0,∀M:ℝ,0≤M→∀ᶠn in atTop,
      |p n*(∫z in D.region\⋃a∈A.points,ball (ξ a n) r,((Z n).u z)^(q n+1))|
        ≤C*Real.exp (-M*p n) := by
  obtain ⟨C,hC,hval⟩:=A.moving_exterior_value_bound hpt hqt hk₀ (fun n=>(hratio n).1) ξ hξ hr
  refine ⟨C*(volume.real D.region+1),by positivity,?_⟩
  intro M hM
  filter_upwards [hval,A.moving_exterior_source_decay hpt hqt hk₀ hratio ξ hξ hr hM]
    with n hval hsrc
  let S:=D.region\⋃a∈A.points,ball (ξ a n) r
  have hSD : S⊆D.region:=sdiff_subset
  have hpoint (z:Plane) (hz:z∈S) : ‖p n*((Z n).u z)^(q n+1)‖≤C*Real.exp (-M*p n) := by
    have hout : ∀a∈A.points,r≤dist z (ξ a n):=by
      intro a ha
      apply le_of_not_gt
      intro hlt
      exact hz.2 (mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,mem_ball.mpr hlt⟩⟩)
    have hu:0<(Z n).u z:=(Z n).positive_u z hz.1
    have hv:0<(Z n).v z:=(Z n).positive_v z hz.1
    have hpu:p n*(Z n).u z≤C:=by
      have hh:=(le_add_of_nonneg_right (abs_nonneg ((Z n).v z))).trans (hval z (subset_closure hz.1) hout)
      rw [abs_of_pos hu] at hh
      have hh':=(le_div_iff₀ (hp n)).mp hh
      nlinarith only [hh']
    have hpow:((Z n).u z)^(q n)≤Real.exp (-M*p n):=
      (le_add_of_nonneg_left (Real.rpow_nonneg hv.le _)).trans (hsrc z (subset_closure hz.1) hout)
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (hp n) (Real.rpow_pos_of_pos hu _)),
      Real.rpow_add hu,Real.rpow_one]
    have hh:=mul_le_mul hpu hpow (Real.rpow_nonneg hu.le _) hC.le
    nlinarith only [hh]
  have hμD : volume D.region<⊤ := lt_of_le_of_lt (measure_mono subset_closure) D.compact.measure_lt_top
  have hμ : volume S<⊤ := lt_of_le_of_lt (measure_mono hSD) hμD
  have hh:=norm_setIntegral_le_of_norm_le_const hμ hpoint
  rw [integral_const_mul,Real.norm_eq_abs] at hh
  have hvol:volume.real S≤volume.real D.region:=measureReal_mono hSD hμD.ne
  change |p n*(∫z in S,((Z n).u z)^(q n+1))|≤_
  apply hh.trans
  calc
    C*Real.exp (-M*p n)*volume.real S ≤ C*Real.exp (-M*p n)*(volume.real D.region+1) :=
      mul_le_mul_of_nonneg_left (hvol.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)
    _ = _ := by ring

end PlanarArxiv.Multicore
