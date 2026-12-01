import LinearActualAdjointIdentity
import LinearAdjointErrorEstimate
import LinearSourceStarIntegral
import LinearTranslationUniformBound
import LinearRadialCutoffCommutator
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology BigOperators
namespace RadialPower.LinearInverse
open ProjectionCell ProjectedLinear ProjectionWeak Residual

def physicalPotentialDifferenceU {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (L : ℝ) (ξ : GramPlane) (B : GramPlane → ℝ) (x : GramPlane) : ℝ :=
  (κ*p)*(max (physicalRadialComponent (amplitudeU p (κ*p) L) (κ*p)
    (Real.exp (-L)) ξ a.u x) 0)^(κ*p-1)-B x

def physicalPotentialDifferenceV {p κ s : ℝ} (a : PowerSolution p (κ*p) s)
    (L : ℝ) (ξ : GramPlane) (A : GramPlane → ℝ) (x : GramPlane) : ℝ :=
  p*(max (physicalRadialComponent (amplitudeV p (κ*p) L) p
    (Real.exp (-L)) ξ a.v x) 0)^(p-1)-A x

/-- Actual weak PDE testing gives the uniform multiplier estimate. Only
the local potential discrepancy bound remains an interface to Lemma3.1;
the actual Gram coercivity, physical translation bound, cutoff commutator
and true source star-norm integrals are all derived in this theorem. -/
theorem uniform_multiplier_from_potential_integrals {n : ℕ} {Ω : Set GramPlane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {k₀ k₁ m l r E σ η CD : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l r) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hE : 0 ≤ E)
    (hσ : 0 < σ) (hη : η ≤ 1) (hCD : 0 ≤ CD)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ q in 𝓝 (0:ℝ),χ q=1) {D R : ℝ}
    (hD : ∀ q,|χ q| ≤ D) (hcut : ∀ q,R ≤ q → χ q=0) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p κ : ℝ,
      P ≤ p → κ∈Icc k₀ k₁ → ∀ (hp : 2 < p) (hq : 2 < κ*p),
      ∀ t ell : Fin n → ℝ, (∀ i,|t i| ≤ E) → (∀ i,|ell i| ≤ E) →
      ∀ a : ∀ i,PowerSolution p (κ*p) (massRatioParameter globalSolution κ+t i/p),
      ∀ ξ : Fin n → GramPlane,
      (∀ i,Metric.ball (ξ i) R ⊆ Ω) →
      Pairwise (fun i j => Disjoint (Metric.ball (ξ i) R) (Metric.ball (ξ j) R)) →
      (∀ i,HasCompactSupport (fun x : GramPlane => χ ‖x-ξ i‖)) →
      (∀ i,tsupport (fun x : GramPlane => χ ‖x-ξ i‖) ⊆ Ω) →
      ∀ (A B u v h₁ h₂ : GramPlane → ℝ) (c : Fin n×Fin 2 → ℝ),
      IsH01Poisson Ω (fun x => A x*v x+h₁ x+physicalMultiplierSource p κ ell χ ξ c x) u →
      IsH01Poisson Ω (fun x => B x*u x+h₂ x+physicalMultiplierSource p κ ell χ ξ c x) v →
      ContinuousOn h₁ (closure Ω) → ContinuousOn h₂ (closure Ω) →
      (∀ i : Fin n,
        let L := p*concentrationRate κ+ell i
        let F := fun x => |χ ‖x-ξ i‖| *
          (|physicalPotentialDifferenceU (a i) L (ξ i) B x|+
            |physicalPotentialDifferenceV (a i) L (ξ i) A x|)
        IntegrableOn F Ω ∧ (∫ x in Ω,F x) ≤ CD*(Real.exp (-(p*concentrationRate κ)))^η) →
      ∀ M : ℝ,0 ≤ M → (∀ x∈Ω,|u x|+|v x| ≤ M) →
        (∑ i,|c i|) ≤ C*(starGauge Ω
            (residualWeight σ (fun i => Real.exp (-(p*concentrationRate κ+ell i))) ξ) h₁+
          starGauge Ω (residualWeight σ (fun i => Real.exp (-(p*concentrationRate κ+ell i))) ξ) h₂+
          (Real.exp (-(p*concentrationRate κ)))^η*M) := by
  have hχ0 : χ 0=1 := (show χ =ᶠ[𝓝 (0:ℝ)] (fun _ => 1) from hnear).eq_of_nhds
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  obtain ⟨Pg,G,hPg,hG,hGram⟩ := global_physical_multiplier_uniform_bound hk₀ hk hE
    hχ.continuous hχ0 hD hcut
  obtain ⟨Pt,T,hPt,hT,hTrans⟩ := actual_physical_translations_uniform_bound hJ hk₀ hk hm hE
  obtain ⟨Pe,J,hPe,hJpos,hComm⟩ := actual_radial_cutoff_commutator_integral hb hχ hnear hcut
    hJ hk₀ hk hm hE
  obtain ⟨Ps,hPs,hShift⟩ := hJ.uniform_shift hk₀ hk hE
  obtain ⟨S,hS,hSource⟩ := actual_source_pair_star_integral (n:=n) hΩ.measurableSet hb hσ
  let K := T*CD+J+D*T*S+1
  have hK : 0 < K := by dsimp [K]; positivity
  let N : ℝ := Fintype.card (Fin n×Fin 2)
  refine ⟨max Pg (max Pt (max Pe Ps)),G*(N+1)*K,
    hPg.trans_le (le_max_left _ _),by dsimp [N]; positivity,?_⟩
  intro p κ hpP hκ hp hq t ell ht hell a ξ hball hdis hcompact hsupp A B u v h₁ h₂ c hu hv hh₁ hh₂ hPot M hM huv
  have hpg : Pg ≤ p := (le_max_left _ _).trans hpP
  have hpt : Pt ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpe : Pe ≤ p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hps : Ps ≤ p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  let δ := fun i => Real.exp (-(p*concentrationRate κ+ell i))
  let ε := Real.exp (-(p*concentrationRate κ))
  let H := starGauge Ω (residualWeight σ δ ξ) h₁+starGauge Ω (residualWeight σ δ ξ) h₂
  have hδ : ∀ i,0 < δ i := fun i => Real.exp_pos _
  have hH : 0 ≤ H := add_nonneg
    (continuous_datum_starGauge hb hh₁ (fun x _ => (residualWeight_bounds σ δ ξ hδ x).1)).2.1
    (continuous_datum_starGauge hb hh₂ (fun x _ => (residualWeight_bounds σ δ ξ hδ x).1)).2.1
  have hε : 0 < ε := Real.exp_pos _
  have hrate : 0 < concentrationRate κ := by
    have hkpos := hk₀.trans_le hκ.1
    unfold concentrationRate
    positivity
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hερ : ε ≤ ε^η := Real.self_le_rpow_of_le_one hε.le hε1 hη
  obtain ⟨hsi,hsb⟩ := hSource δ ξ hδ h₁ h₂ hh₁ hh₂
  have hPair (i : Fin n×Fin 2) :
      |∫ x in Ω,physicalMultiplierSource p κ ell χ ξ c x*
        physicalTranslationTest (a i.1) χ (p*concentrationRate κ+ell i.1) (ξ i.1) i.2 x| ≤
          K*(H+ε^η*M) := by
    let L := p*concentrationRate κ+ell i.1
    let Tu := physicalTranslationU (a i.1) L (ξ i.1) i.2
    let Tv := physicalTranslationV (a i.1) L (ξ i.1) i.2
    let cut := fun x : GramPlane => χ ‖x-ξ i.1‖
    have hcentral := hShift p κ (t i.1) hps hκ (ht i.1)
    have he : ‖EuclideanSpace.basisFun (Fin 2) ℝ i.2‖ ≤ 1 := by simp
    have htb (x : GramPlane) : |Tu x|+|Tv x| ≤ T :=
      (hTrans p κ _ (ell i.1) hpt hκ hcentral (hell i.1)).2.2
        (a i.1) (ξ i.1) x _ he
    have hc := (hComm p κ _ (ell i.1) hpe hκ hcentral (hell i.1)).2.2
      (a i.1) (ξ i.1) _ he
    have hi := actual_physical_adjoint_testing hp hq t ell a hχ.continuous hD hcut Ω hΩ hb ξ
      (fun j => radial_cutoff_contDiff hχ hnear (ξ j)) hcompact hsupp hdis c hu hv i
    dsimp only at hi hc
    rw [hi.2]
    have hbound := adjoint_error_integral_three_bounds hΩ.measurableSet hM hT.le hD0 huv
      (fun x _ => htb x) (fun x _ => hD ‖x-ξ i.1‖)
      (hPot i.1).1 hc.1 hsi hi.1 (hPot i.1).2 hc.2 hsb
    have hcommSmall : M*J*ε ≤ M*J*(ε^η) :=
      mul_le_mul_of_nonneg_left hερ (mul_nonneg hM hJpos.le)
    have hcoef : T*CD+J ≤ K := by
      dsimp [K]
      linarith [mul_nonneg (mul_nonneg hD0 hT.le) hS.le]
    have hsource : D*T*S ≤ K := by
      dsimp [K]
      linarith [mul_nonneg hT.le hCD]
    calc
      _ ≤ M*T*CD*(ε^η)+M*J*ε+D*T*S*H := hbound
      _ ≤ (T*CD+J)*(ε^η*M)+(D*T*S)*H := by nlinarith only [hcommSmall]
      _ ≤ K*(ε^η*M)+K*H := add_le_add
        (mul_le_mul_of_nonneg_right hcoef (mul_nonneg (Real.rpow_nonneg hε.le _) hM))
        (mul_le_mul_of_nonneg_right hsource hH)
      _ = _ := by ring
  have hGbound := hGram n p κ hpg hκ t ell ht hell a Ω ξ hball hdis c
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hPair i)
  have hsum' : (∑ i : Fin n×Fin 2,|∫ x in Ω,physicalMultiplierSource p κ ell χ ξ c x*
      physicalTranslationTest (a i.1) χ (p*concentrationRate κ+ell i.1) (ξ i.1) i.2 x|) ≤
      N*(K*(H+ε^η*M)) := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N] using hsum
  calc
    _ ≤ G*(N*(K*(H+ε^η*M))) := hGbound.trans (mul_le_mul_of_nonneg_left hsum' hG.le)
    _ ≤ G*(N+1)*K*(H+ε^η*M) := by
      have hz : 0 ≤ G*K*(H+ε^η*M) := by positivity
      nlinarith only [hz]
    _ = _ := rfl

end RadialPower.LinearInverse
