import PaperConstructionScaledOuterRate
import PaperReducedActualOuterCoefficientRate
import ConstructionFiniteCoefficientJets
import PaperConstructionGreenCompactBounds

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

/-- The same actual corrected solution has the literal canonical coefficients
in its outer expansion, with a uniform logarithmic rate on the full closure. -/
theorem actual_family_canonical_outer_closed_rate {N : ℕ} {Ω : Set E}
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
        let eU := fun x : E => p*a.correctedU t x-∑ i, canonicalOuterCoefficientU t.1*canonicalGreen hΩ hb hgraph (x,d.ξ i)
        let eV := fun x : E => p*a.correctedV t x-∑ i, canonicalOuterCoefficientV t.1*canonicalGreen hΩ hb hgraph (x,d.ξ i)
        ∀ x ∈ closure Ω, (∀ i, r ≤ ‖x-d.ξ i‖) →
          ContDiffWithinAt ℝ 1 eU (closure Ω) x ∧ ContDiffWithinAt ℝ 1 eV (closure Ω) x ∧
          ∀ n : ℕ, n ≤ 1 →
            ‖iteratedFDerivWithin ℝ n eU (closure Ω) x‖+
              ‖iteratedFDerivWithin ℝ n eV (closure Ω) x‖ ≤ C*(1+Real.log p)/p := by
  obtain ⟨P₁,D,hP₁,hD,herror⟩ := actual_family_scaled_outer_closed_rate
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hM hCc hr
  obtain ⟨P₂,L,hP₂,hL,hcoef⟩ := actual_background_outer_coefficients_uniform_log_rate
    (Cg := Cg) (Cr := Cg) (K := K) (ρ := ρ) hΩ hb hgraph hJ hk₀ hk hH
  let T : Set E := ⋃ i : Fin N, (fun ξ : Fin N → E => ξ i) '' K
  have hT : IsCompact T := isCompact_iUnion fun i => hK.image (continuous_apply i)
  have hTΩ : T ⊆ Ω := by
    intro x hx
    obtain ⟨i,ξ,hξ,rfl⟩ := mem_iUnion.mp hx
    exact hinside ξ hξ i (mem_ball_self (by positivity))
  obtain ⟨B,hB,hgreen⟩ := (canonicalGreen_closed_compact_jets hΩ hb hgraph hholder hα₀ hα₀1 hT hTΩ hr).1
  refine ⟨P₁+P₂+1,D+(N : ℝ)*L*B,by positivity,by positivity,?_⟩
  intro p hp a t d eU eV x hx hfar
  have hp₁ : P₁ ≤ p := by linarith
  have hp₂ : P₂ ≤ p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  let AU := fun i => 2*Real.pi*amplitudeU d.p (d.κ*d.p)
    (d.p*concentrationRate d.κ+(d.z i).1)*
    massA (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/(d.κ*d.p)
  let AV := fun i => 2*Real.pi*amplitudeV d.p (d.κ*d.p)
    (d.p*concentrationRate d.κ+(d.z i).1)*
    massB (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/d.p
  let G := fun i (y : E) => canonicalGreen hΩ hb hgraph (y,d.ξ i)
  let du := fun i => p*AU i-canonicalOuterCoefficientU t.1
  let dv := fun i => p*AV i-canonicalOuterCoefficientV t.1
  let f := fun y : E => p*a.correctedU t y-∑ i,(p*AU i)*G i y
  let g := fun y : E => p*a.correctedV t y-∑ i,(p*AV i)*G i y
  let u := fun y : E => ∑ i,du i*G i y
  let v := fun y : E => ∑ i,dv i*G i y
  have hh := herror p hp₁ a t x hx hfar
  change ContDiffWithinAt ℝ 1 f (closure Ω) x ∧ ContDiffWithinAt ℝ 1 g (closure Ω) x ∧
    ∀ n : ℕ, n ≤ 1 → ‖iteratedFDerivWithin ℝ n f (closure Ω) x‖+
      ‖iteratedFDerivWithin ℝ n g (closure Ω) x‖ ≤ D/p at hh
  have hg i := hgreen (d.ξ i) (mem_iUnion.mpr ⟨i,d.ξ,d.hξ,rfl⟩) x hx (hfar i)
  have huniq := finite_C2_uniqueDiffOn_closure hΩ hgraph
  have hu := finite_coefficient_within_jet_bound huniq hx du G
    (fun i => (hg i).1) (fun i n hn => (hg i).2 n hn)
  have hv := finite_coefficient_within_jet_bound huniq hx dv G
    (fun i => (hg i).1) (fun i n hn => (hg i).2 n hn)
  have hcoeff i : |du i|+|dv i| ≤ L*(1+Real.log p)/p := by
    have ht := hcoef d (by change P₂ ≤ (a.d t).p; rw [a.hdp]; exact hp₂) i
    dsimp only at ht
    simpa only [du,dv,AU,AV,d,a.hdp,a.hdk] using ht
  have heU : eU = fun y => f y+u y := by
    funext y
    simp only [eU,f,u,du,G,sub_mul,Finset.sum_sub_distrib]
    ring
  have heV : eV = fun y => g y+v y := by
    funext y
    simp only [eV,g,v,dv,G,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [heU,heV]
  refine ⟨hh.1.add hu.1,hh.2.1.add hv.1,?_⟩
  intro n hn
  have hn' : (n : ℕ∞ω) ≤ 1 := by exact_mod_cast hn
  rw [fun_iteratedFDerivWithin_add_apply (hh.1.of_le hn') (hu.1.of_le hn') huniq hx,
    fun_iteratedFDerivWithin_add_apply (hh.2.1.of_le hn') (hv.1.of_le hn') huniq hx]
  have hsum : (∑ i, |du i|)+(∑ i, |dv i|) ≤ (N : ℝ)*(L*(1+Real.log p)/p) := by
    rw [←Finset.sum_add_distrib]
    exact (Finset.sum_le_sum (fun i _ => hcoeff i)).trans_eq (by simp)
  have hlog := Real.log_nonneg hp1
  have hDp : D/p ≤ D*(1+Real.log p)/p :=
    div_le_div_of_nonneg_right (by nlinarith) hp0.le
  calc
    _ ≤ (‖iteratedFDerivWithin ℝ n f (closure Ω) x‖+‖iteratedFDerivWithin ℝ n u (closure Ω) x‖)+
      (‖iteratedFDerivWithin ℝ n g (closure Ω) x‖+‖iteratedFDerivWithin ℝ n v (closure Ω) x‖) :=
      add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ = (‖iteratedFDerivWithin ℝ n f (closure Ω) x‖+‖iteratedFDerivWithin ℝ n g (closure Ω) x‖)+
      (‖iteratedFDerivWithin ℝ n u (closure Ω) x‖+‖iteratedFDerivWithin ℝ n v (closure Ω) x‖) := by ring
    _ ≤ D/p+((∑ i, |du i|)*B+(∑ i, |dv i|)*B) :=
      add_le_add (hh.2.2 n hn) (add_le_add (hu.2 n hn) (hv.2 n hn))
    _ = D/p+((∑ i, |du i|)+(∑ i, |dv i|))*B := by ring
    _ ≤ D*(1+Real.log p)/p+((N : ℝ)*(L*(1+Real.log p)/p))*B :=
      add_le_add hDp (mul_le_mul_of_nonneg_right hsum hB.le)
    _ = (D+(N : ℝ)*L*B)*(1+Real.log p)/p := by ring

end PlanarArxiv.Construction
