import LinearActualContinuousEstimate
import LinearActualContinuousMultiplier

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem pairSupremum_le_component_suprema {Ω:Set E} (hb:Bornology.IsBounded Ω)
    {u v:E→ℝ} (hu:ContinuousOn u (closure Ω)) (hv:ContinuousOn v (closure Ω)) :
    pairSupremum Ω u v ≤ starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v := by
  have hsu:=continuous_datum_starGauge hb hu (w:=fun _=>1) (fun _ _=>le_rfl)
  have hsv:=continuous_datum_starGauge hb hv (w:=fun _=>1) (fun _ _=>le_rfl)
  by_cases he:Ω.Nonempty
  · apply csSup_le (he.image (fun x=>|u x|+|v x|))
    rintro y ⟨x,hx,rfl⟩
    simpa only [mul_one] using add_le_add (hsu.2.2 x hx) (hsv.2.2 x hx)
  · simp [pairSupremum,starGauge,Set.not_nonempty_iff_eq_empty.mp he]

theorem ActualLinearBackground.forcingSize_nonneg {N:ℕ} {Ω:Set E}
    {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}
    (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K) (σ:ℝ)
    {f g:E→ℝ} (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω)) :
    0≤d.forcingSize σ f g := by
  have hw:∀x∈Ω,1≤residualWeight σ
      (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ x :=
    fun x _=>(residualWeight_bounds σ _ _ (fun _=>Real.exp_pos _) x).1
  exact add_nonneg (continuous_datum_starGauge hb hf hw).2.1
    (continuous_datum_starGauge hb hg hw).2.1

/-- A single uniform threshold and constant give the actual continuous-data
existence, uniqueness and both manuscript norm estimates. The remaining
all-exponent second-order Sobolev and parameter-continuity conclusions are
not asserted by this partial Proposition 3.3 entry. -/
theorem actual_continuous_solution_with_uniform_bounds {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l r ρ H Cg Cr σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0<σ) (hσ2:σ≤2) (hη:0<η) (hη1:η<1) (hηm : η < m-2)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hcut:∀s,3*ρ ≤ s → χ s=0) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,
      P≤d.p → ∃S:((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ)) →L[ℝ]
        (((closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ))×(Fin N×Fin 2→ℝ)),
      ∀(f g:E→ℝ) (hf:ContinuousOn f (closure Ω)) (hg:ContinuousOn g (closure Ω)),
        let z:=S (closedContinuousDatum hb f hf,closedContinuousDatum hb g hg)
        let u:=closedDatumExtension z.1.1
        let v:=closedDatumExtension z.1.2
        d.Solution χ f g u v z.2 ∧
        ContDiffOn ℝ 1 u (closure Ω) ∧ ContDiffOn ℝ 1 v (closure Ω) ∧
        EqOn u (fun _=>0) (frontier Ω) ∧ EqOn v (fun _=>0) (frontier Ω) ∧
        starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v ≤ C*d.p*d.forcingSize σ f g ∧
        (∑j,|z.2 j|)≤C*(d.forcingSize σ f g+
          (Real.exp (-(d.p*concentrationRate d.κ)))^η*
            (starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v)) ∧
        ∀u' v' c',d.Solution χ f g u' v' c' →
          EqOn u' u (closure Ω) ∧ EqOn v' v (closure Ω) ∧ c'=z.2 := by
  obtain ⟨P₁,hP₁,hop⟩:=actual_continuous_projected_solution_operator hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨P₂,C₂,hP₂,hC₂,hest⟩:=actual_continuous_projected_uniform_estimate hΩ hb hgraph
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨P₃,C₃,hP₃,hC₃,hcoef⟩:=actual_continuous_multiplier_bound hΩ hb hgraph
    hJ hk₀ hk (by linarith : 2 < m) hρ hH hCg hCr hinside hsep hσ hη hη1 hηm hχ hnear hχb hcut
  refine ⟨max P₁ (max P₂ P₃),max C₂ C₃,hP₁.trans_le (le_max_left _ _),
    hC₂.trans_le (le_max_left _ _),?_⟩
  intro d hdp
  obtain ⟨S,hS⟩:=hop d ((le_max_left _ _).trans hdp)
  refine ⟨S,?_⟩
  intro f g hf hg
  let z:=S (closedContinuousDatum hb f hf,closedContinuousDatum hb g hg)
  let u:=closedDatumExtension z.1.1
  let v:=closedDatumExtension z.1.2
  obtain ⟨hs,hu1,hv1,huz,hvz,hunique⟩:=hS f g hf hg
  have hp₂:P₂≤d.p := (le_max_left _ _).trans ((le_max_right _ _).trans hdp)
  have hp₃:P₃≤d.p := (le_max_right _ _).trans ((le_max_right _ _).trans hdp)
  have hn:starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v≤C₂*d.p*d.forcingSize σ f g :=
    (hest d hp₂ f g u v z.2 hf hg hs).2
  have hs0:=d.forcingSize_nonneg σ hf hg
  have hp0:0≤d.p := (zero_lt_one.trans d.hp).le
  have hn':starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v≤
      max C₂ C₃*d.p*d.forcingSize σ f g :=
    hn.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C₂ C₃) hp0) hs0)
  have hc:(∑j,|z.2 j|)≤C₃*(d.forcingSize σ f g+
      (Real.exp (-(d.p*concentrationRate d.κ)))^η*pairSupremum Ω u v) :=
    hcoef d hp₃ f g u v z.2 hf hg hs
  have hsu : 0 ≤ starGauge Ω (fun _=>1) u :=
    (continuous_datum_starGauge hb hs.hu (fun _ _=>le_rfl)).2.1
  have hsv : 0 ≤ starGauge Ω (fun _=>1) v :=
    (continuous_datum_starGauge hb hs.hv (fun _ _=>le_rfl)).2.1
  have hε:0≤(Real.exp (-(d.p*concentrationRate d.κ)))^η := Real.rpow_nonneg (Real.exp_pos _).le _
  have hcoeff:(∑j,|z.2 j|) ≤ max C₂ C₃*(d.forcingSize σ f g+
      (Real.exp (-(d.p*concentrationRate d.κ)))^η*
        (starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v)) := by
    apply hc.trans
    calc
      _ ≤ C₃*(d.forcingSize σ f g+(Real.exp (-(d.p*concentrationRate d.κ)))^η*
          (starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (pairSupremum_le_component_suprema hb hs.hu hs.hv) hε)) hC₃.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right C₂ C₃)
        (add_nonneg hs0 (mul_nonneg hε (add_nonneg hsu hsv)))
  exact ⟨hs,hu1,hv1,huz,hvz,hn',hcoeff,hunique⟩

end RadialPower.LinearInverse
