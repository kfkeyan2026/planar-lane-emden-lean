import NecessaryPreclassificationMatching
import NecessaryEnergyLimitBridge
import ReversePohozaevFiniteMassIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace RadialPower.LocalDefects
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem mass_hyperbola_ratio_formulas {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a*b=2*(a+b)) :
    let κ := a/b
    0 < κ ∧ a=2*(1+κ) ∧ b=2*(1+κ⁻¹) ∧
    1/b=κ/(2*(1+κ)) ∧ 2/a=1/(1+κ) ∧ 2/b=κ/(1+κ) := by
  dsimp only
  have habb : a/b*b=a := div_mul_cancel₀ _ hb.ne'
  have hκ : 0 < a/b := div_pos ha hb
  have h1 : 0 < 1+a/b := by positivity
  have hae : a=2*(1+a/b) := by
    apply (mul_right_cancel₀ hb.ne')
    nlinarith [habb,hab]
  have hbe : b=2*(1+(a/b)⁻¹) := by
    rw [inv_div]
    apply (mul_right_cancel₀ ha.ne')
    have hh := div_mul_cancel₀ b ha.ne'
    nlinarith [hh,hab]
  refine ⟨hκ,hae,hbe,?_,?_,?_⟩
  · apply (div_eq_div_iff hb.ne' (mul_ne_zero (by norm_num) h1.ne')).mpr
    nlinarith [hae,habb]
  · apply (div_eq_div_iff ha.ne' h1.ne').mpr
    linarith
  · apply (div_eq_div_iff hb.ne' h1.ne').mpr
    nlinarith [hae,habb]

/-- Literal conclusions on the same given normalized sequence. The entire
equations, finite masses and hyperbola are derived by the supplying theorem. -/
structure ActualNecessaryLimits {D : PlanarPDE.Domain}
    (s : PositiveLocalSequence D) (U V : E → ℝ) (κ : ℝ) : Prop where
  ratio_pos : 0 < κ
  integrable_u : Integrable (fun x=>Real.exp (U x))
  integrable_v : Integrable (fun x=>Real.exp (V x))
  equation_u : ∀x,-Laplacian.laplacian U x=Real.exp (V x)
  equation_v : ∀x,-Laplacian.laplacian V x=Real.exp (U x)
  mass_u : entireSourceMass V=2*(1+κ)
  mass_v : entireSourceMass U=2*(1+κ⁻¹)
  ratio : Tendsto (fun n=>s.q n/s.p n) atTop (𝓝 κ)
  scale : Tendsto (fun n=>s.logScale n/s.p n) atTop (𝓝 (κ/(2*(1+κ))))
  amplitude_u : Tendsto s.A atTop (𝓝 (Real.exp (1/(1+κ))))
  amplitude_v : Tendsto s.B atTop (𝓝 (Real.exp (κ/(1+κ))))
  center_u : Tendsto (fun n=>(s.solution n).u (s.ξ n)) atTop
    (𝓝 (Real.exp (1/(1+κ))))
  center_v : Tendsto (fun n=>(s.solution n).v (s.ξ n)) atTop
    (𝓝 (Real.exp (κ/(1+κ))))

namespace PositiveLocalSequence
variable {D : PlanarPDE.Domain}

theorem actual_necessary_mass_amplitude_limits (s : PositiveLocalSequence D)
    {U V : E → ℝ} (hU : ContDiff ℝ 2 U) (hV : ContDiff ℝ 2 V)
    (hu : ∀K:ℝ,TendstoUniformlyOn s.U U atTop (closedBall (0:E) K))
    (hv : ∀K:ℝ,TendstoUniformlyOn s.V V atTop (closedBall (0:E) K))
    (hu2 : ∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.U n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 U x)))
    (hv2 : ∀x,Tendsto (fun n=>iteratedFDeriv ℝ 2 (s.V n) x) atTop
      (𝓝 (iteratedFDeriv ℝ 2 V x)))
    (ht : s.ExtendedOrdinaryTightness)
    (hbu : Tendsto s.boundaryU atTop (𝓝 0))
    (hbv : Tendsto s.boundaryV atTop (𝓝 0)) :
    ∃κ:ℝ, ActualNecessaryLimits s U V κ := by
  obtain ⟨hIV,hIU,ha,hb,hP,hr,hL,hA,hB,hcu,hcv⟩ :=
    s.actual_preclassification_matching hU hV hu hv hu2 hv2 ht hbu hbv
  have hab : entireSourceMass V*entireSourceMass U=
      2*(entireSourceMass V+entireSourceMass U) :=
    ReversePohozaev.actual_finite_mass_entire_pair_mass_identity hU hV
      (fun x=>(hP x).1) (fun x=>(hP x).2) hIU hIV
  obtain ⟨hk,heA,heB,heL,heU,heV⟩ := mass_hyperbola_ratio_formulas ha hb hab
  refine ⟨entireSourceMass V/entireSourceMass U,
    hk,hIU,hIV,(fun x=>(hP x).1),(fun x=>(hP x).2),heA,heB,hr,?_,?_,?_,?_,?_⟩
  · simpa only [heL] using hL
  · simpa only [heU] using hA
  · simpa only [heV] using hB
  · simpa only [heU] using hcu
  · simpa only [heV] using hcv

end PositiveLocalSequence

namespace ActualNecessaryLimits
variable {D : PlanarPDE.Domain} {s : PositiveLocalSequence D} {U V : E → ℝ} {κ : ℝ}

theorem comparable (h : ActualNecessaryLimits s U V κ) :
    ∃c C:ℝ,0<c ∧ 0<C ∧ ∀n,c ≤ s.q n/s.p n ∧ s.q n/s.p n ≤ C := by
  obtain ⟨B,hB⟩ := h.ratio.isBoundedUnder_le.bddAbove_range
  have hi := h.ratio.inv₀ h.ratio_pos.ne'
  obtain ⟨A,hA⟩ := hi.isBoundedUnder_le.bddAbove_range
  let C := max B 1
  let M := max A 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨1/M,C,by positivity,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro n
  have hr : 0 < s.q n/s.p n := div_pos (s.q_pos n) (s.p_pos n)
  have hh : (s.q n/s.p n)⁻¹≤M := (hA ⟨n,rfl⟩).trans (le_max_left _ _)
  constructor
  · rw [one_div]
    exact (inv_le_comm₀ hM hr).mpr hh
  · exact (hB ⟨n,rfl⟩).trans (le_max_left _ _)

theorem energy_limits (h : ActualNecessaryLimits s U V κ)
    (hU : Continuous U) (hV : Continuous V)
    (hu : ∀K:ℝ,TendstoUniformlyOn s.U U atTop (closedBall (0:E) K))
    (hv : ∀K:ℝ,TendstoUniformlyOn s.V V atTop (closedBall (0:E) K))
    (ht : s.ExtendedOrdinaryTightness) {C:ℝ}
    (hheight : ∀n x,x∈ball (s.ξ n) s.ρ →
      (s.solution n).u x/s.A n+(s.solution n).v x/s.B n≤C) :
    Tendsto (fun n=>s.p n*(∫x in ball (s.ξ n) s.ρ,
      ((s.solution n).v x)^(s.p n+1))) atTop
      (𝓝 (2*Real.pi*Real.exp 1*(2*(1+κ⁻¹)))) ∧
    Tendsto (fun n=>s.p n*(∫x in ball (s.ξ n) s.ρ,
      ((s.solution n).u x)^(s.q n+1))) atTop
      (𝓝 (2*Real.pi*Real.exp 1*(2*(1+κ⁻¹)))) := by
  obtain ⟨huE,hvE⟩ := s.actual_energy_limits_from_matching hU hV hu hv
    (s.ordinary_tightness_of_extended ht) hheight h.ratio_pos.ne'
    h.amplitude_u h.amplitude_v h.ratio
  have h1 : 1+κ ≠ 0 := ne_of_gt (by linarith [h.ratio_pos])
  have hexp : Real.exp (1/(1+κ))*Real.exp (κ/(1+κ))=Real.exp 1 := by
    rw [←Real.exp_add]
    congr 1
    field_simp
  have hmu : (∫x,Real.exp (V x))=2*Real.pi*(2*(1+κ)) := by
    have hh := h.mass_u
    dsimp only [entireSourceMass] at hh
    exact (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hh |>.trans (mul_comm _ _)
  have hmv : (∫x,Real.exp (U x))=2*Real.pi*(2*(1+κ⁻¹)) := by
    have hh := h.mass_v
    dsimp only [entireSourceMass] at hh
    exact (div_eq_iff (by positivity : 2*Real.pi≠0)).mp hh |>.trans (mul_comm _ _)
  have heU : (1/κ)*Real.exp (1/(1+κ))*Real.exp (κ/(1+κ))*(∫x,Real.exp (V x))=
      2*Real.pi*Real.exp 1*(2*(1+κ⁻¹)) := by
    rw [mul_assoc (1/κ),hexp,hmu]
    field_simp [h.ratio_pos.ne']
    ring
  have heV : Real.exp (1/(1+κ))*Real.exp (κ/(1+κ))*(∫x,Real.exp (U x))=
      2*Real.pi*Real.exp 1*(2*(1+κ⁻¹)) := by
    rw [hexp,hmv]
    ring
  exact ⟨by simpa only [heU] using huE,by simpa only [heV] using hvE⟩

end ActualNecessaryLimits
end RadialPower.LocalDefects
