import ProjectionAmbientFourthLifting
import ProjectionLiftingPoissonNorm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace RadialPower.ProjectionCell
open ProjectionTail ProjectionSpatial ProjectionWeak ProjectionBoundaryRegularity

/-- The literal physical remainder liftings give actual C2 sources and H01
Poisson solutions with uniformly small original-domain energy. Source jets on
any fixed bounded ambient set retain the paper's exact epsilon factor. -/
theorem actual_physical_remainder_uniform_poisson_energy {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {S : Set Plane} (hSb : Bornology.IsBounded S)
    {k₀ k₁ m l u d E : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0 < k₀)
    (hk : k₀ ≤ k₁) (hm : 2 < m) (hd : 0 < d) (hE : 0 ≤ E) :
    ∃ P C : ℝ,0 < P ∧ 0 < C ∧ ∀ p κ s ell : ℝ,
      P ≤ p → κ ∈ Icc k₀ k₁ → s ∈ Icc l u → |ell| ≤ E →
      2 < p ∧ 2 < κ*p ∧ -(κ*p) < s ∧ ∀ a : PowerSolution p (κ*p) s,
      ∀ ξ : Plane,Metric.ball ξ d ⊆ Ω →
      let F := fun x => exteriorCutoff ξ d hd x * physicalRemainderU a ell ξ x
      let G := fun x => exteriorCutoff ξ d hd x * physicalRemainderV a ell ξ x
      let f := fun x => -Laplacian.laplacian F x
      let g := fun x => -Laplacian.laplacian G x
      ContDiff ℝ 4 F ∧ ContDiff ℝ 4 G ∧
      EqOn F (physicalRemainderU a ell ξ) (frontier Ω) ∧
      EqOn G (physicalRemainderV a ell ξ) (frontier Ω) ∧
      ContDiff ℝ 2 f ∧ ContDiff ℝ 2 g ∧
      (∀ x ∈ S,∀ n : ℕ,n ≤ 2 →
        ‖iteratedFDeriv ℝ n f x‖+‖iteratedFDeriv ℝ n g x‖ ≤
          C * (Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
      ∃ PF PG : Plane → ℝ,IsH01Poisson Ω f PF ∧ IsH01Poisson Ω g PG ∧
        ∀ wF : DeGiorgi.MemW1pWitness 2 PF Ω,
        ∀ wG : DeGiorgi.MemW1pWitness 2 PG Ω,
          w12Size wF+w12Size wG ≤
            C * (Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨P,D,hP,hD,hDb⟩ := actual_physical_remainder_uniform_ambient_four_lifting
    hΩ hΩb (hΩb.union hSb) hJ hk₀ hk hm hd hE
  obtain ⟨A,hA,hAb⟩ := four_lifting_poisson_uniform_bound hΩ hΩb
  refine ⟨P,(4+2*A)*D,hP,by positivity,?_⟩
  intro p κ s ell hp hκ hs hell
  obtain ⟨hp2,hq2,hstart,hactual⟩ := hDb p κ s ell hp hκ hs hell
  refine ⟨hp2,hq2,hstart,?_⟩
  intro a ξ hball
  obtain ⟨hF,hG,hFb,hGb,hjets⟩ := hactual a ξ hball
  let M : ℝ := D*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  have hp0 : 0 < p := by linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hFj (x : Plane) (hx : x ∈ Ω ∪ S) (n : ℕ) (hn : n ≤ 4) :
      ‖iteratedFDeriv ℝ n
        (fun y => exteriorCutoff ξ d hd y * physicalRemainderU a ell ξ y) x‖ ≤ M :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hjets x hx n hn)
  have hGj (x : Plane) (hx : x ∈ Ω ∪ S) (n : ℕ) (hn : n ≤ 4) :
      ‖iteratedFDeriv ℝ n
        (fun y => exteriorCutoff ξ d hd y * physicalRemainderV a ell ξ y) x‖ ≤ M :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (hjets x hx n hn)
  obtain ⟨hf,hfj,PF,hPF,_huniqueF,heF⟩ := hAb _ hF M hM (Ω ∪ S)
    (fun _ hx => Or.inl hx) hFj
  obtain ⟨hg,hgj,PG,hPG,_huniqueG,heG⟩ := hAb _ hG M hM (Ω ∪ S)
    (fun _ hx => Or.inl hx) hGj
  refine ⟨hF,hG,hFb,hGb,hf,hg,?_,PF,PG,hPF,hPG,?_⟩
  · intro x hx n hn
    have hbound := add_le_add (hfj x (Or.inr hx) n hn) (hgj x (Or.inr hx) n hn)
    have hlarge : 2*M+2*M ≤ (4+2*A)*M := by nlinarith
    exact hbound.trans (hlarge.trans_eq (by dsimp [M]; ring))
  · intro wF wG
    have hbound := add_le_add (heF wF) (heG wG)
    have hlarge : A*M+A*M ≤ (4+2*A)*M := by nlinarith
    exact hbound.trans (hlarge.trans_eq (by dsimp [M]; ring))

end RadialPower.ProjectionCell
