import PaperConstructionActualOuterError
import PaperReducedActualCorrectionGramDecay

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
  ProjectionBoundaryRegularity
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A genuine uniform O(1/p) outer error for p times the same corrected
solution, before replacing the actual matching coefficients by their limits. -/
theorem actual_family_scaled_outer_closed_rate {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η M Cc r : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2+σ < m) (hρ : 0 < ρ) (hH : 0 ≤ H) (hCg : 0 ≤ Cg)
    {K : Set (Fin N → E)} (hK : IsCompact K)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
    (hsep : ∀ ξ ∈ K, ∀ i j, i ≠ j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ : 0 < σ) (hσ2 : σ ≤ 2) (hη : 0 < η) (hη1 : η < 1) (hηm : η ≤ m-2-σ)
    {χ : ℝ → ℝ} (hχb : ∀ s, |χ s| ≤ 1) (hχ : ContDiff ℝ 2 χ)
    (hnear : ∀ᶠ s in 𝓝 (0 : ℝ), χ s = 1) (hM : 0 < M) (hCc : 0 ≤ Cc) (hr : 0 < r) :
    ∃ P C : ℝ, 0 < P ∧ 0 < C ∧ ∀ p : ℝ, P ≤ p →
      ∀ a : ActualReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η M Cc p χ K,
      ∀ t : Icc k₀ k₁ × K,
        let d := a.d t
        let AU := fun i => 2*Real.pi*amplitudeU d.p (d.κ*d.p)
          (d.p*concentrationRate d.κ+(d.z i).1)*
          massA (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/(d.κ*d.p)
        let AV := fun i => 2*Real.pi*amplitudeV d.p (d.κ*d.p)
          (d.p*concentrationRate d.κ+(d.z i).1)*
          massB (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/d.p
        let eU := fun x : E => p*a.correctedU t x-∑ i, (p*AU i)*canonicalGreen hΩ hb hgraph (x,d.ξ i)
        let eV := fun x : E => p*a.correctedV t x-∑ i, (p*AV i)*canonicalGreen hΩ hb hgraph (x,d.ξ i)
        ∀ x ∈ closure Ω, (∀ i, r ≤ ‖x-d.ξ i‖) →
          ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
          ∀ n : ℕ, n ≤ 1 →
            ‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+
              ‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖ ≤ C/p := by
  obtain ⟨P,D,hP,hD,herror⟩ := actual_family_outer_closed_error
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hr
  let lam0 := k₀/(2*(1+k₁))
  have hlam : 0 < lam0 := (concentrationRate_compact_bounds hk₀
    (show k₀ ∈ Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  let B := 1/(lam0*(m-2))
  let F := (1/(lam0*(η/2)))^2
  have hm2 : 0 < m-2 := by linarith
  have hB : 0 < B := by dsimp [B]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  refine ⟨P,D*(B+F),hP,by positivity,?_⟩
  intro p hp a t d AU AV eU eV x hx hfar
  have hp0 : 0 < p := hP.trans_le hp
  let ε := Real.exp (-(p*concentrationRate t.1))
  let f := fun y : E => a.correctedU t y-∑ i, AU i*canonicalGreen hΩ hb hgraph (y,d.ξ i)
  let g := fun y : E => a.correctedV t y-∑ i, AV i*canonicalGreen hΩ hb hgraph (y,d.ξ i)
  have hh := herror p hp a t x hx hfar
  change ContDiffWithinAt ℝ 1 f (closure Ω) x ∧ ContDiffWithinAt ℝ 1 g (closure Ω) x ∧
    ∀ n : ℕ, n ≤ 1 →
      ‖iteratedFDerivWithin ℝ n f (closure Ω) x‖+
        ‖iteratedFDerivWithin ℝ n g (closure Ω) x‖ ≤ D*(ε^(m-2)/p+ε^η) at hh
  have heU : eU = fun y => p*f y := by
    funext y
    simp only [eU,f,mul_sub,Finset.mul_sum,mul_assoc]
  have heV : eV = fun y => p*g y := by
    funext y
    simp only [eV,g,mul_sub,Finset.mul_sum,mul_assoc]
  rw [heU,heV]
  refine ⟨contDiffWithinAt_const.mul hh.1,contDiffWithinAt_const.mul hh.2.1,?_⟩
  intro n hn
  have hn' : (n : ℕ∞ω) ≤ 1 := by exact_mod_cast hn
  have huniq := finite_C2_uniqueDiffOn_closure hΩ hgraph
  have hf := iteratedFDerivWithin_const_smul_apply (𝕜 := ℝ) (a := p) (hh.1.of_le hn') huniq hx
  have hg := iteratedFDerivWithin_const_smul_apply (𝕜 := ℝ) (a := p) (hh.2.1.of_le hn') huniq hx
  have hf' : ‖iteratedFDerivWithin ℝ n (fun y => p*f y) (closure Ω) x‖ =
      p*‖iteratedFDerivWithin ℝ n f (closure Ω) x‖ := by
    change ‖iteratedFDerivWithin ℝ n (p • f) (closure Ω) x‖ = _
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hp0] using congrArg norm hf
  have hg' : ‖iteratedFDerivWithin ℝ n (fun y => p*g y) (closure Ω) x‖ =
      p*‖iteratedFDerivWithin ℝ n g (closure Ω) x‖ := by
    change ‖iteratedFDerivWithin ℝ n (p • g) (closure Ω) x‖ = _
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_pos hp0] using congrArg norm hg
  rw [hf',hg',←mul_add]
  have hbnd : ε^(m-2) ≤ B/p := exponential_power_inverse_bound hp0 hlam
    (concentrationRate_compact_bounds hk₀ t.1.property).2.1 (by linarith)
  have hfbnd : p*ε^η ≤ F/p := scaled_exponential_power_reciprocal hp0 hlam
    (concentrationRate_compact_bounds hk₀ t.1.property).2.1 hη
  calc
    _ ≤ p*(D*(ε^(m-2)/p+ε^η)) := mul_le_mul_of_nonneg_left (hh.2.2 n hn) hp0.le
    _ = D*(ε^(m-2)+p*ε^η) := by field_simp
    _ ≤ D*(B/p+F/p) := mul_le_mul_of_nonneg_left (add_le_add hbnd hfbnd) hD.le
    _ = D*(B+F)/p := by ring

end PlanarArxiv.Construction
