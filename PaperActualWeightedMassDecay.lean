import PaperActualWeightedMassBound
import LinearWeightedMassDecay
import LinearScaledConcentration

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PlanarArxiv.Construction
open RadialPower RadialPower.LinearInverse
open PlanarPDE.NormalizedBoundary
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The literal weighted full-source masses are o(1/p). The smallness of
the true potential error is derived from exponential concentration; the
actual finite-p Green identity and every uniform constant come from the
previous quantitative theorem. Only the actual outer trace tending to zero
remains as the interface to the independent signed-Green argument. -/
theorem actual_projected_weighted_mass_decay {N : ℕ} {Ω : Set E}
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l r R H Cg Cr η σ : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l r) (hk₀ : 0 < k₀) (hk : k₀ ≤ k₁)
    (hm : 2 < m) (hR : 0 < R) (hH : 0 ≤ H) (hCg : 0 ≤ Cg) (hCr : 0 ≤ Cr)
    (hη : 0 < η) (hη1 : η < 1) (hηm : η < m-2) (hσ : 0 < σ) :
    ∃P : ℝ,0<P ∧ ∀p κ : ℕ→ℝ,∀κ₀ : ℝ,
      Tendsto p atTop atTop → Tendsto κ atTop (𝓝 κ₀) → 0<κ₀ →
      (∀n,κ n∈Icc k₀ k₁) → (∀n,P≤p n) →
      ∀hp : ∀n,1<p n,∀hq : ∀n,1<κ n*p n,
      ∀ξ : ℕ→Fin N→E,∀z : ℕ→Fin N→ℝ×ℝ,
      (∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H) → ∀RU RV : ℕ→Fin N→E→ℝ,
      (∀n,ActualProjectionSpec hΩ hbΩ hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n) (RV n)) →
      (∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hbΩ hgraph)
        (fun x y=>canonicalGreen hΩ hbΩ hgraph (x,y)) (ξ n) (z n)=0) →
      ∀i : Fin N,(∀n,Metric.closedBall (ξ n i) R⊆Ω) →
      (∀n x,x∈Metric.ball (ξ n i) R → |actualErrorU hΩ hbΩ hgraph (p n) (κ n) (ξ n) (z n) i x|+
        |actualErrorV hΩ hbΩ hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖) →
      (∀n x,x∈Metric.ball (ξ n i) R →
        |localRemainderU hΩ hbΩ hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n) i x|+
        |localRemainderV hΩ hbΩ hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n) i x|≤
          Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n) →
      ∀χ : ℝ→ℝ,ContDiff ℝ 1 χ → (∀ᶠs in 𝓝 (0:ℝ),χ s=1) →
      ∀T : ℝ,(∀s, T ≤ s → χ s=0) →
      (∀n (j : Fin N),j≠i → Disjoint (Metric.closedBall (ξ n i) R) (Metric.ball (ξ n j) T)) →
      ∀c : ℕ→Fin N×Fin 2→ℝ,∀u v f g : ℕ→E→ℝ,
      (∀n,ContDiffOn ℝ 1 (f n) Ω) → (∀n,ContDiffOn ℝ 1 (g n) Ω) →
      (∀n,ContinuousOn (f n) (closure Ω)) → (∀n,ContinuousOn (g n) (closure Ω)) →
      (∀n,ContinuousOn (u n) (closure Ω)) → (∀n,ContinuousOn (v n) (closure Ω)) →
      (∀n,IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hbΩ hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
        (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (u n)) →
      (∀n,IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hbΩ hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
        (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (v n)) →
      ∀M : ℝ,0≤M → (∀n x,x∈Ω → |u n x|+|v n x|≤M) →
      ∀b : ℕ→ℝ,(∀n,0≤b n) → Tendsto b atTop (𝓝 0) →
      (∀n θ,|u n (physicalCircle (ξ n i) R θ)|+|v n (physicalCircle (ξ n i) R θ)|≤b n) →
      let δ := fun n j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))
      Tendsto (fun n=>p n*(starGauge Ω (residualWeight σ (δ n) (ξ n)) (f n)+
        starGauge Ω (residualWeight σ (δ n) (ξ n)) (g n))) atTop (𝓝 0) →
      let A := fun n=>projectedPotentialU hΩ hbΩ hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n)
      let B := fun n=>projectedPotentialV hΩ hbΩ hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n)
      let K := fun n=>matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n)
      let Su := fun n=>matchedDilationU (p n) (κ n) (hp n) (hq n) (z n i).2 (z n i).1 (ξ n i)
      let Sv := fun n=>matchedDilationV (p n) (κ n) (hp n) (hq n) (z n i).2 (z n i).1 (ξ n i)
      Tendsto (fun n=>p n*(Sv n (physicalCircle (ξ n i) R 0)*
        (∫x in Metric.ball (ξ n i) R,A n x*v n x+(f n x+K n x))+
        Su n (physicalCircle (ξ n i) R 0)*(∫x in Metric.ball (ξ n i) R,B n x*u n x+(g n x+K n x))))
        atTop (𝓝 0) := by
  obtain ⟨P,C,hP,_hC,hMass⟩ := actual_projected_weighted_mass_bound (N:=N)
    hΩ hbΩ hgraph hJ hk₀ hk hm hR hH hCg hCr hη hη1 hηm hσ
  refine ⟨P,hP,?_⟩
  intro p κ κ₀ hpl hκl hκ₀ hκI hpP hp hq ξ z hz RU RV hspec hmatch i hBall hErr hRem
    χ hχ hnear T hcut hdis c u v f g hf hg hfc hgc huc hvc hu hv M hM hval b hb hbl htrace
  dsimp only
  intro hstar
  have hp0 : ∀n,0<p n := fun n=>zero_lt_one.trans (hp n)
  have he := scaled_concentration_power_tendsto_zero hpl hκl hκ₀ hk₀ hκI hp0 hη
  apply weighted_mass_decay (C:=C) (M:=M) (D:=C) hp0 _ hstar he hbl
  intro n
  have hh := hMass (p n) (κ n) (hpP n) (hκI n) (hp n) (hq n) (ξ n) (z n) (hz n)
    (RU n) (RV n) (hspec n) (hmatch n) i (hBall n) (hErr n) (hRem n)
    χ hχ hnear T hcut (hdis n) (c n) (u n) (v n) (f n) (g n)
    (hf n) (hg n) (hfc n) (hgc n) (huc n) (hvc n) (hu n) (hv n) M (b n) hM (hb n) (hval n) (htrace n)
  dsimp only at hh
  convert hh using 1
  ring

end PlanarArxiv.Construction
