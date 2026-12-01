import PaperReducedCanonicalGreenSymmetry
import PaperConstructionMatching
import PaperNonlinearCorrectedClassical
import PaperReducedActualOuterSumC1
import ReducedPoleFlux

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.ReducedEquations RadialPower.NonlinearFixedPoint
open scoped NNReal
namespace PlanarArxiv.Construction
open NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Actual normalized outer errors and their ordinary first derivatives on
the fixed testing circles, before passing to the canonical coefficient limits. -/
theorem uniform_actual_projected_circle_C1 {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀ x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg Cr : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hρ : 0 < ρ) (hH : 0 ≤ H)
    {K : Set (Fin N→E)} (hinside : ∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃P C : ℝ,0 < P ∧ 0 < C ∧
      ∀d : ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P ≤ d.p→
      let AU:=fun i=>2*Real.pi*amplitudeU d.p (d.κ*d.p)
        (d.p*concentrationRate d.κ+(d.z i).1)*
        massA (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/(d.κ*d.p)
      let AV:=fun i=>2*Real.pi*amplitudeV d.p (d.κ*d.p)
        (d.p*concentrationRate d.κ+(d.z i).1)*
        massB (matchedProfile d.p d.κ (d.z i).2 d.hp d.hq)/d.p
      let eU:=fun x:E=>d.p*d.sumU x-∑i,(d.p*AU i)*canonicalGreen hΩ hb hgraph (x,d.ξ i)
      let eV:=fun x:E=>d.p*d.sumV x-∑i,(d.p*AV i)*canonicalGreen hΩ hb hgraph (x,d.ξ i)
      ∀i : Fin N,∀θ : ℝ,let x:=d.ξ i+(3*ρ) • circleNormal θ
        ContDiffAt ℝ 1 eU x ∧ ContDiffAt ℝ 1 eV x ∧
        |eU x|+|eV x|+‖fderiv ℝ eU x‖+‖fderiv ℝ eV x‖ ≤
          C*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) := by
  obtain ⟨P,D,hP,hD,hSum⟩ := uniform_actual_projected_sum_outer_C1
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hinside hρ
  refine ⟨P,2*D,hP,by positivity,?_⟩
  intro d hp AU AV eU eV i θ x
  have hp0 : 0 < d.p := lt_trans zero_lt_one d.hp
  have hdist : ‖x-d.ξ i‖=3*ρ := by
    simp only [x,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,circleNormal_norm,
      mul_one,abs_of_pos (by positivity : 0 < 3*ρ)]
  have hball : x∈ball (d.ξ i) (4*ρ) := by
    simp only [mem_ball,dist_eq_norm,hdist]
    linarith
  have hx : x∈Ω := hinside d.ξ d.hξ i hball
  have hfar (j : Fin N) : ρ ≤ ‖x-d.ξ j‖ := by
    by_cases hj : j=i
    · subst j; rw [hdist]; linarith
    · have hh : x∉ball (d.ξ j) (4*ρ) := fun hjb=>
        Set.disjoint_left.mp (hsep d.ξ d.hξ i j (Ne.symm hj)) hball hjb
      have hn : 4*ρ ≤ ‖x-d.ξ j‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hh
      linarith
  let f:=fun y:E=>d.sumU y-∑j,AU j*canonicalGreen hΩ hb hgraph (y,d.ξ j)
  let g:=fun y:E=>d.sumV y-∑j,AV j*canonicalGreen hΩ hb hgraph (y,d.ξ j)
  have hs := hSum d hp x hx hfar
  change ContDiffAt ℝ 1 f x ∧ ContDiffAt ℝ 1 g x ∧
    ∀n : ℕ,n ≤ 1→‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖ ≤
      D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p at hs
  have heU : eU=(fun y=>d.p*f y) := by
    funext y
    simp only [eU,f,mul_sub,Finset.mul_sum,mul_assoc]
  have heV : eV=(fun y=>d.p*g y) := by
    funext y
    simp only [eV,g,mul_sub,Finset.mul_sum,mul_assoc]
  have hscale (a : E→ℝ) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (fun y=>d.p*a y) x‖=d.p*‖iteratedFDeriv ℝ n a x‖ := by
    simpa only [one_smul,zero_add,one_pow,mul_one] using
      norm_iteratedFDeriv_positive_affine_rescale a 0 (δ:=1) (a:=d.p) zero_lt_one hp0 n x
  have hj (n : ℕ) (hn : n ≤ 1) :
      ‖iteratedFDeriv ℝ n eU x‖+‖iteratedFDeriv ℝ n eV x‖ ≤
        D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) := by
    rw [heU,heV,hscale,hscale,←mul_add]
    have hh := mul_le_mul_of_nonneg_left (hs.2.2 n hn) hp0.le
    have he : d.p*(D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2)/d.p)=
      D*(Real.exp (-(d.p*concentrationRate d.κ)))^(m-2) := by field_simp
    rwa [he] at hh
  refine ⟨heU.symm ▸ (contDiffAt_const.mul hs.1),heV.symm ▸ (contDiffAt_const.mul hs.2.1),?_⟩
  have h0:=hj 0 (by norm_num)
  have h1:=hj 1 (by norm_num)
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h0
  simp only [norm_iteratedFDeriv_one] at h1
  linarith

end PlanarArxiv.Construction
