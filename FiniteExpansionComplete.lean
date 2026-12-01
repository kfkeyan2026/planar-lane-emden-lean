import FiniteExpansionCorrectorStatement
import FiniteExpansionArgumentDecayUniform
import FiniteExpansionProfileCompactBounded

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Filter MeasureTheory PlanarRadial RadialShooting
open scoped Topology ContDiff
noncomputable section

namespace RadialPower

theorem finiteProfileMap_original_exponents (p κ s r : ℝ) (hp : 1<p) (hq : 1<κ*p) :
    finiteProfileMap (1/p) κ s r=
      ((globalPowerSolution p (κ*p) s hp hq).u r,
        (globalPowerSolution p (κ*p) s hp hq).v r) := by
  have hp' : 1 < 1/(1/p) := by simpa using hp
  have hq' : 1 < κ/(1/p) := by simpa [div_div] using hq
  have htransport (x y : ℝ) (hx : x=p) (hy : y=κ*p) (hx1 : 1<x) (hy1 : 1<y) :
      ((globalPowerSolution x y s hx1 hy1).u r,(globalPowerSolution x y s hx1 hy1).v r)=
      ((globalPowerSolution p (κ*p) s hp hq).u r,(globalPowerSolution p (κ*p) s hp hq).v r) := by
    subst x
    subst y
    rfl
  exact (finiteProfileMap_eq (1/p) κ s r hp' hq').trans
    (htransport _ _ (by simp) (by simp) hp' hq')

/-- The simultaneous assertions for one actual finite IVP at the original
exponents p and q=kappa*p. Every error uses literal values and actual
derivatives. The named coefficient tuple is (a,b,c,d), including s in c. -/
def FiniteExpansionPointStatement (m p κ s Cs K Cp Cm D : ℝ) : Prop :=
  ∃ hp : 1<p, ∃ hq : 1<κ*p,
  let a := globalPowerSolution p (κ*p) s hp hq
  (∀ other : PowerSolution p (κ*p) s, ∀ r ≥ 0,
    a.u r=other.u r ∧ a.v r=other.v r) ∧
  (∀ r ≥ 0,
    powerSource p (a.v r)+powerSource (κ*p) (a.u r) ≤ Cs*(1+r)^(-m) ∧
    |a.u r|+|a.v r| ≤ K*radialLogWeight r ∧
    finiteProfileMap (1/p) κ s r=(a.u r,a.v r)) ∧
  IntegrableOn (fun r => r*powerSource p (a.v r)) (Ioi 0) ∧
  IntegrableOn (fun r => r*powerSource (κ*p) (a.u r)) (Ioi 0) ∧
  IntegrableOn (fun r => r*Real.log r*powerSource p (a.v r)) (Ioi 0) ∧
  IntegrableOn (fun r => r*Real.log r*powerSource (κ*p) (a.u r)) (Ioi 0) ∧
  finiteCoefficientMap (1/p) κ s=((massA a,massB a),(tailC a,tailD a)) ∧
  (∀ r ≥ 0, DifferentiableAt ℝ (fun σ => finiteProfileMap (1/p) κ σ r) s) ∧
  DifferentiableAt ℝ (finiteCoefficientMap (1/p) κ) s ∧
  profileC1GaugesBounded globalSolution (κ,s) (1/p) ∧
  profileC1Remainder globalSolution (κ,s) (1/p) ≤ Cp*(1/p)^2 ∧
  coefficientC1Remainder globalSolution (κ,s) (1/p) ≤ Cm*(1/p)^2 ∧
  coefficientC1Distance globalSolution (κ,s) (1/p) ≤ D*(1/p)

/-- All conclusions of the expansion proposition refer to this same hJ.
The baseline estimates share one cutoff. Higher orders and bounded argument
shifts may require larger cutoffs, without changing the interval J. -/
structure FiniteExpansionResult {k₀ k₁ m l u : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) : Prop where
  uniform : ∃ P Cs K Cp Cm D : ℝ,
    0 < P ∧ 0 < Cs ∧ 0 < K ∧ 0 < Cp ∧ 0 < Cm ∧ 0 < D ∧
    ∀ p κ s : ℝ, P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
      FiniteExpansionPointStatement m p κ s Cs K Cp Cm D
  argument_decay : ∀ (N : ℕ) (H : ℝ), 0 ≤ H → ∃ P C : ℝ,
    0 < P ∧ 0 < C ∧ ∀ p κ s : ℝ,
    P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
    1 < p ∧ 1 < κ*p ∧ (N:ℝ) < p ∧ (N:ℝ) < κ*p ∧
    ContDiff ℝ N (powerSource p) ∧ ContDiff ℝ N (powerSource (κ*p)) ∧
    (∀ a : PowerSolution p (κ*p) s, ∀ n ≤ N, ∀ r ≥ 0, ∀ x y : ℝ,
      |x| ≤ H → |y| ≤ H →
      |iteratedDeriv n (powerSource p) (a.v r+x)|+
        |iteratedDeriv n (powerSource (κ*p)) (a.u r+y)| ≤ C*(1+r)^(-m))
  corrector : ∀ κ ∈ Icc k₀ k₁, ∀ s, ∀ hs : s ∈ Icc l u,
    FirstCorrectorClassicalStatement (globalSolution s) (hJ.finite hs) κ
  correction_integrals : ∀ κ ∈ Icc k₀ k₁, ∀ s, ∀ hs : s ∈ Icc l u,
    FirstCorrectorMomentStatement globalSolution (hJ.finite hs) κ
  limiting_smooth : ∀ s ∈ Icc l u, ∀ N : ℕ,
    ContDiffAt ℝ N (entireCoefficientMap globalSolution) s
  limiting_joint_smooth : ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u, ∀ N : ℕ,
    ContDiffAt ℝ N (fun z : ℝ×ℝ => entireCoefficientMap globalSolution z.2) (κ,s)
  correction_joint_smooth : ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u, ∀ N : ℕ,
    ContDiffAt ℝ N (fun z : ℝ×ℝ => correctorMomentFamily globalSolution z.1 z.2) (κ,s)
  profile_central_derivatives : ∀ κ ∈ Icc k₀ k₁, ∀ s ∈ Icc l u, ∀ r ≥ 0,
    DifferentiableAt ℝ (fun σ => ((globalSolution σ).u r,(globalSolution σ).v r)) s ∧
    DifferentiableAt ℝ (fun σ => correctorPairFamily globalSolution κ σ r) s
  finite_fixed_order_smooth : ∀ N : ℕ, ∃ P : ℝ, 0 < P ∧ ∀ p κ s : ℝ,
    P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u →
    1 < p ∧ 1 < κ*p ∧
    ContDiffAt ℝ N (fun z : (ℝ×ℝ)×ℝ => finiteCoefficientMap (1/z.1.1) z.1.2 z.2) ((p,κ),s)

theorem ExpansionParameterInterval.finite_expansion_result
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hm : 2 < m) : FiniteExpansionResult hJ := by
  refine ⟨?_,fun N H hH => hJ.uniform_shifted_argument_decay hk₀ hm N hH,
    fun κ _ s hs => firstCorrector_classical_statement (globalSolution s) (hJ.finite hs) κ,
    fun κ _ s hs => firstCorrector_moment_statement globalSolution (hJ.finite hs) κ,
    fun s hs N => entireCoefficientMap_contDiffAt globalSolution (hJ.finite hs) N,
    fun κ _ s hs N => (entireCoefficientMap_contDiffAt globalSolution (hJ.finite hs) N).comp
      (κ,s) contDiffAt_snd,
    fun κ hκ s hs N => correctorMomentFamily_joint_contDiffAt globalSolution
      (hJ.finite hs) (hk₀.trans_le hκ.1) N,
    fun κ hκ s hs r hr => ⟨
      (entirePairFamily_hasDerivAt_from_ratioBranch globalSolution (hJ.finite hs)
        (hk₀.trans_le hκ.1) hr).differentiableAt,
      (correctorPairFamily_hasDerivAt globalSolution (hJ.finite hs)
        (hk₀.trans_le hκ.1) hr).differentiableAt⟩,
    fun N => hJ.uniform_coefficient_fixed_order_smooth_p hk₀ N⟩
  obtain ⟨Ps,Cs,K,hPs,hCs,hK,hsource⟩ := hJ.uniform_bounds hk₀ hm
  obtain ⟨Pp,Cp,_hPp,hCp,hprofile⟩ := hJ.uniform_profile_C1_bounded hk₀
  obtain ⟨Pm,Cm,D,hPm,hCm,hD,hcoeff⟩ := hJ.uniform_actual_coefficient_C1_p hk₀
  refine ⟨max Ps (max Pp Pm),Cs,K,Cp,Cm,D,
    hPs.trans_le (le_max_left _ _),hCs,hK,hCp,hCm,hD,?_⟩
  intro p κ s hp hκ hs
  have hpS : Ps ≤ p := (le_max_left _ _).trans hp
  have hpP : Pp ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpM : Pm ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans hp)
  obtain ⟨hp1,hq1,hunique,hiA,hiB,hiC,hiD,hname,hcd,hcm,hD'⟩ := hcoeff p κ s hpM hκ hs
  obtain ⟨_hpS,_hqS,_hstart,hdecay⟩ := hsource p κ s hpS hκ hs
  obtain ⟨⟨_hpP,_hqP,hpd⟩,hbounded,hcp⟩ := hprofile p hpP κ hκ s hs
  refine ⟨hp1,hq1,hunique,?_,hiA,hiB,hiC,hiD,hname,hpd,hcd,hbounded,hcp,hcm,hD'⟩
  intro r hr
  have hd := hdecay (globalPowerSolution p (κ*p) s hp1 hq1) r hr
  exact ⟨hd.1,hd.2,finiteProfileMap_original_exponents p κ s r hp1 hq1⟩

/-- Proposition 2.12: an actual common extended shooting interval and all
its source, whole-half-line profile C1, corrector, coefficient and fixed-order
parameter conclusions. Only the original compact-ratio/decay hypotheses
are inputs; no expansion or expected decay is assumed. -/
theorem finite_expansion_complete {k₀ k₁ m : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hmUpper : m < min (2*(1+k₀)) (2*(1+1/k₁))) :
    ∃ l u : ℝ, ∃ hJ : ExpansionParameterInterval k₀ k₁ m l u, FiniteExpansionResult hJ := by
  obtain ⟨l,u,hJ⟩ := expansion_parameter_interval_exists hk₀ hk hm
    (lt_min_iff.mp hmUpper).1 (lt_min_iff.mp hmUpper).2
  exact ⟨l,u,hJ,hJ.finite_expansion_result hk₀ hm⟩

/-- The same entry with the manuscript's actual limiting-mass margin,
rather than its equivalent explicit endpoint formulas. -/
theorem finite_expansion_original_mass_margin {k₀ k₁ m : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁) (hm : 2 < m)
    (hmargin : ∀ κ ∈ Icc k₀ k₁,
      m < shootingMassA globalSolution (massRatioParameter globalSolution κ) ∧
      m < shootingMassB globalSolution (massRatioParameter globalSolution κ)) :
    ∃ l u : ℝ, ∃ hJ : ExpansionParameterInterval k₀ k₁ m l u, FiniteExpansionResult hJ := by
  have hA := (hmargin k₀ ⟨le_rfl,hk⟩).1
  have hB := (hmargin k₁ ⟨hk,le_rfl⟩).2
  rw [(massRatioParameter_masses globalSolution hk₀).1] at hA
  rw [(massRatioParameter_masses globalSolution (hk₀.trans_le hk)).2] at hB
  exact finite_expansion_complete hk₀ hk hm (lt_min hA hB)

end RadialPower

#print axioms RadialPower.finiteProfileMap_original_exponents
#print axioms RadialPower.ExpansionParameterInterval.finite_expansion_result
#print axioms RadialPower.finite_expansion_complete
#print axioms RadialPower.finite_expansion_original_mass_margin
