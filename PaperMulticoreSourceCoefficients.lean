import PaperMulticoreLocalSourceWeak
import PaperMulticoreCanonicalIdentification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.Multicore
open PlanarPDE PlanarPDE.CommonConcentration PlanarPDE.NormalizedBoundary
open RadialPower.LocalDefects RadialPower.ReversePohozaev
local notation "Plane" => PlanarPDE.Plane

/-- The actual source atoms are identified from source tightness, not
from energy quantization alone. These are the coefficients of the
P-scaled Green fields; converting to p gives 2π Aκ bκ and 2π Bκ bκ. -/
theorem TightPeakLimit.source_atom_coefficients {D : Domain}
    {hg : ∀x∈frontier D.region,C2GraphBoundaryAt D.region x}
    {p q : ℕ→ℝ} {hp : ∀n,0<p n} {hq : ∀n,0<q n}
    {Z : ∀n,Solution D (p n) (q n)} {A : EnergyAtoms D p q hp hq Z}
    {ξ : ℕ→Plane} {k₀ k₁ R : ℝ}
    (T : TightPeakLimit D hg p q hp hq Z A ξ k₀ k₁ R)
    {a : closure D.region} (ha : a∈A.points)
    (hξ : Tendsto ξ atTop (𝓝 (a:Plane)))
    (hball : closedBall (a:Plane) R⊆D.region)
    (hsep : ∀b∈A.points,b≠a→R<dist b a) :
    (T.sourceV : Measure (closure D.region)).real {a}=8*Real.pi*Real.exp (1/(1+T.κ)) ∧
    (T.sourceU : Measure (closure D.region)).real {a}=8*Real.pi*Real.exp (T.κ/(1+T.κ)) := by
  let s := T.localSequence
  let AU := Real.exp (1/(1+T.κ))
  let AV := Real.exp (T.κ/(1+T.κ))
  have hAU : 0<AU := Real.exp_pos _
  have hAV : 0<AV := Real.exp_pos _
  have hsa : a∈T.energy.points := T.points_eq.symm ▸ ha
  have hsξ : Tendsto s.ξ atTop (𝓝 (a:Plane)) := by
    rw [show s.ξ=ξ∘T.j from T.center_eq]
    exact hξ.comp T.strictMono.tendsto_atTop
  have hsball : closedBall (a:Plane) (2*s.ρ)⊆D.region := by
    rw [show s.ρ=R/2 from T.radius_eq,show 2*(R/2)=R by ring]
    exact hball
  have hssep : ∀b∈T.energy.points,b≠a→2*s.ρ<dist b a := by
    rw [show s.ρ=R/2 from T.radius_eq,show 2*(R/2)=R by ring,T.points_eq]
    exact hsep
  have hP n : 0≤P (s.p n) (s.q n) := by
    have hp' := s.p_pos n
    have hq' := s.q_pos n
    unfold P
    positivity
  have hγ := scaled_power_movingBall_limit D (fun n=>(s.solution n).v)
    (fun n=>(s.solution n).continuous_v) (fun n=>(s.solution n).positive_v)
    s.p (fun n=>P (s.p n) (s.q n)) s.p_pos hP T.local_source_weak.1
    T.energy.points _ T.source.atomicV hsa (show 0≤(T.sourceV : Measure (closure D.region)).real {a} from measureReal_nonneg)
    s.ρ_pos hsball hssep s.ξ hsξ
  have hη := scaled_power_movingBall_limit D (fun n=>(s.solution n).u)
    (fun n=>(s.solution n).continuous_u) (fun n=>(s.solution n).positive_u)
    s.q (fun n=>P (s.p n) (s.q n)) s.q_pos hP T.local_source_weak.2
    T.energy.points _ T.source.atomicU hsa (show 0≤(T.sourceU : Measure (closure D.region)).real {a} from measureReal_nonneg)
    s.ρ_pos hsball hssep s.ξ hsξ
  have hn := normalized_physical_source_mass_limits s.p_pos s.q_pos T.ratio_pos hAU hAV
    T.necessary.ratio T.necessary.amplitude_u T.necessary.amplitude_v s.A_pos s.B_pos hγ hη
  have hu : ∀K:ℝ,TendstoUniformlyOn s.U T.U atTop (closedBall 0 K) := by
    rw [show s.U=fun n=>peakNormalizedU Z ξ (T.j n) from T.normalizedU_eq]
    exact fun K=>(T.firstJets K).1
  have hv : ∀K:ℝ,TendstoUniformlyOn s.V T.V atTop (closedBall 0 K) := by
    rw [show s.V=fun n=>peakNormalizedV Z ξ (T.j n) from T.normalizedV_eq]
    exact fun K=>(T.firstJets K).2.1
  have hm := s.actual_mass_limits_of_tightness T.smoothU.continuous T.smoothV.continuous hu hv T.tightness
  have hmU : Tendsto s.massU atTop (𝓝 (2*(1+T.κ))) := by
    simpa only [show (∫x,Real.exp (T.V x))/(2*Real.pi)=2*(1+T.κ) from T.necessary.mass_u] using hm.2.2.1
  have hmV : Tendsto s.massV atTop (𝓝 (2*(1+T.κ⁻¹))) := by
    simpa only [show (∫x,Real.exp (T.U x))/(2*Real.pi)=2*(1+T.κ⁻¹) from T.necessary.mass_v] using hm.2.2.2
  have hmassU n : s.massU n*(2*Real.pi)=(s.q n/s.A n)*(∫x in ball (s.ξ n) s.ρ,(s.solution n).v x^(s.p n)) := by
    rw [←(actual_sources_physical_integrals s n).1,(s.source_total_integrals n).1]
    exact div_mul_cancel₀ _ (by positivity)
  have hmassV n : s.massV n*(2*Real.pi)=(s.p n/s.B n)*(∫x in ball (s.ξ n) s.ρ,(s.solution n).u x^(s.q n)) := by
    rw [←(actual_sources_physical_integrals s n).2,(s.source_total_integrals n).2]
    exact div_mul_cancel₀ _ (by positivity)
  have hUeq := tendsto_nhds_unique hn.1 ((hmU.mul_const (2*Real.pi)).congr hmassU)
  have hVeq := tendsto_nhds_unique hn.2 ((hmV.mul_const (2*Real.pi)).congr hmassV)
  have hk := T.ratio_pos
  have h1 : 0<1+T.κ := by positivity
  constructor
  · have hh := (div_eq_iff (show 2*AU≠0 by positivity)).mp hUeq
    apply (mul_left_cancel₀ h1.ne')
    nlinarith only [hh]
  · have hh := (div_eq_iff (show 2*T.κ*AV≠0 by positivity)).mp hVeq
    have heq : 2*(1+T.κ⁻¹)*(2*Real.pi)*(2*T.κ*AV)=(T.κ+1)*(8*Real.pi*AV) := by
      field_simp [hk.ne']
      ring
    rw [heq] at hh
    exact (mul_left_cancel₀ (show T.κ+1≠0 by positivity)) hh

end PlanarArxiv.Multicore
