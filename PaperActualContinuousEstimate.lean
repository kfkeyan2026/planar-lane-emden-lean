import LinearActualContinuousEstimate
import PaperActualContinuousOperator
import LinearContinuousDataTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
open scoped NNReal
noncomputable section
open Set Filter Metric MeasureTheory Function RadialShooting
open scoped Topology BigOperators BoundedContinuousFunction ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

namespace ActualLinearBackground
variable {N:ℕ} {Ω:Set E} {hΩ:IsOpen Ω} {hb:Bornology.IsBounded Ω}
    {hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x} {k₀ k₁ ρ H Cg Cr m:ℝ}
    {K:Set (Fin N→E)}

def forcingSize (d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K)
    (σ:ℝ) (f g:E→ℝ) : ℝ :=
  starGauge Ω (residualWeight σ
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ) f+
  starGauge Ω (residualWeight σ
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ) g
end ActualLinearBackground

/-- The actual bounded inverse and genuine smooth approximation extend the
uniform estimate to every continuous forcing and every actual weak solution.
Neither an inverse nor a smooth-data estimate is a premise of this theorem. -/
theorem actual_continuous_projected_uniform_estimate {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,BoundaryGeometry.HolderGeometry.C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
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
      P≤d.p → ∀f g u v c,
      ContinuousOn f (closure Ω) → ContinuousOn g (closure Ω) →
      d.Solution χ f g u v c →
      (∀x∈Ω,|u x|+|v x|≤C*d.p*d.forcingSize σ f g) ∧
      starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v≤C*d.p*d.forcingSize σ f g := by
  obtain ⟨P₁,C,hP₁,hC,hest⟩:=actual_C1_projected_uniform_estimate hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  obtain ⟨P₂,hP₂,hop⟩:=actual_continuous_projected_solution_operator hΩ hb hgraph hholder hα hα1
    hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hσ hσ2 hη hη1 hηm hχb hχ hnear hcut
  refine ⟨max P₁ P₂,2*C,hP₁.trans_le (le_max_left _ _),by positivity,?_⟩
  intro d hdp f g u v c hf hg hs
  obtain ⟨S,hS⟩:=hop d ((le_max_right _ _).trans hdp)
  let X:=closure Ω →ᵇ ℝ
  let T:(X×X) →L[ℝ] (X×X):=(ContinuousLinearMap.fst ℝ (X×X) (Fin N×Fin 2→ℝ)).comp S
  let w:E→ℝ:=residualWeight σ
    (fun j=>Real.exp (-(d.p*concentrationRate d.κ+(d.z j).1))) d.ξ
  have hw:∀x∈Ω,1≤w x := fun x _=>(residualWeight_bounds σ _ _ (fun _=>Real.exp_pos _) x).1
  have hsm:∀a b:X,
      (∃F:E→ℝ,ContDiff ℝ ∞ F ∧ ∀x:closure Ω,F x=a x) →
      (∃G:E→ℝ,ContDiff ℝ ∞ G ∧ ∀x:closure Ω,G x=b x) →
      ∀x (hx:x∈Ω),|(T (a,b)).1 ⟨x,subset_closure hx⟩|+
        |(T (a,b)).2 ⟨x,subset_closure hx⟩|≤
        (C*d.p)*(starGauge Ω w (closedDatumExtension a)+starGauge Ω w (closedDatumExtension b)) := by
    intro a b ⟨F,hF,hFa⟩ ⟨G,hG,hGb⟩ x hx
    have ha:closedContinuousDatum hb F hF.continuous.continuousOn=a := by
      ext y
      exact hFa y
    have hb':closedContinuousDatum hb G hG.continuous.continuousOn=b := by
      ext y
      exact hGb y
    have hsol: d.Solution χ F G (closedDatumExtension (S (a,b)).1.1)
        (closedDatumExtension (S (a,b)).1.2) (S (a,b)).2 := by
      simpa only [ha,hb'] using (hS F G hF.continuous.continuousOn hG.continuous.continuousOn).1
    let e:=d.toC1Data χ F G _ _ _ hF.continuous.continuousOn hG.continuous.continuousOn
      (hF.of_le (by simp)).contDiffOn (hG.of_le (by simp)).contDiffOn hsol
    have hh:|closedDatumExtension (S (a,b)).1.1 x|+|closedDatumExtension (S (a,b)).1.2 x|≤
        C*d.p*(starGauge Ω w F+starGauge Ω w G) :=
      (hest e ((le_max_left _ _).trans hdp)).1 x hx
    have hsa:starGauge Ω w F=starGauge Ω w (closedDatumExtension a) :=
      starGauge_eq_of_eqOn (fun y hy=>(hFa ⟨y,subset_closure hy⟩).trans
        (closedDatumExtension_apply a y (subset_closure hy)).symm)
    have hsb:starGauge Ω w G=starGauge Ω w (closedDatumExtension b) :=
      starGauge_eq_of_eqOn (fun y hy=>(hGb ⟨y,subset_closure hy⟩).trans
        (closedDatumExtension_apply b y (subset_closure hy)).symm)
    rw [hsa,hsb,closedDatumExtension_apply _ x (subset_closure hx),
      closedDatumExtension_apply _ x (subset_closure hx)] at hh
    exact hh
  have hall:=smooth_estimate_extends_to_continuous hb hw T (C*d.p) hsm
  let a:=closedContinuousDatum hb f hf
  let b:=closedContinuousDatum hb g hg
  have hsa:starGauge Ω w (closedDatumExtension a)=starGauge Ω w f :=
    starGauge_eq_of_eqOn (fun x hx=>closedDatumExtension_apply a x (subset_closure hx))
  have hsb:starGauge Ω w (closedDatumExtension b)=starGauge Ω w g :=
    starGauge_eq_of_eqOn (fun x hx=>closedDatumExtension_apply b x (subset_closure hx))
  obtain ⟨hu,hv,_⟩:=(hS f g hf hg).2.2.2.2.2 u v c hs
  have hpoint:∀x∈Ω,|u x|+|v x|≤C*d.p*d.forcingSize σ f g := by
    intro x hx
    have hh:=hall a b x hx
    rw [hsa,hsb] at hh
    rw [hu (subset_closure hx),hv (subset_closure hx),
      closedDatumExtension_apply _ x (subset_closure hx),
      closedDatumExtension_apply _ x (subset_closure hx)]
    exact hh
  have hsize:0≤d.forcingSize σ f g :=
    add_nonneg (continuous_datum_starGauge hb hf hw).2.1
      (continuous_datum_starGauge hb hg hw).2.1
  have hnonneg:0≤C*d.p*d.forcingSize σ f g :=
    mul_nonneg (mul_nonneg hC.le (zero_lt_one.trans d.hp).le) hsize
  constructor
  · intro x hx
    nlinarith only [hpoint x hx,hnonneg]
  · have hsum:starGauge Ω (fun _=>1) u+starGauge Ω (fun _=>1) v≤
        2*(C*d.p*d.forcingSize σ f g) :=
      (paired_starGauge_bound hnonneg (fun _ _=>by norm_num)
        (fun x hx=>by simpa only [div_one] using hpoint x hx)).2.2
    nlinarith only [hsum]

end PlanarArxiv.Construction
