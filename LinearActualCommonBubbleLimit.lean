import LinearActualBubbleLimit
import LinearFiniteSubsequence

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory RadialShooting
open scoped Topology ContDiff BigOperators
namespace RadialPower.LinearInverse
open ProjectedLinear ProjectionCell Residual Geometric Matching MatchingGreen ProjectionWeak
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The two physical blowup profiles, their actual coefficient-ratio equations,
boundedness, and simultaneous local value and derivative convergence. -/
def ActualBubbleLimitAt {N : ℕ} (p κ : ℕ → ℝ) (κ₀ M : ℝ)
    (ξ : ℕ → Fin N → E) (z : ℕ → Fin N → ℝ × ℝ)
    (u v : ℕ → E → ℝ) (i : Fin N) (φ : ℕ → ℕ) (U V : E → ℝ) : Prop :=
  let δ := fun n => Real.exp (-(p n * concentrationRate (κ n) + (z n i).1))
  ContDiff ℝ 2 U ∧ ContDiff ℝ 2 V ∧ (∀ x, |U x| + |V x| ≤ M) ∧
    (∀ x, -Laplacian.laplacian U x = translationCoefficientU κ₀ / translationCoefficientV κ₀ *
      Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).v ‖x‖) * V x) ∧
    (∀ x, -Laplacian.laplacian V x = translationCoefficientV κ₀ / translationCoefficientU κ₀ *
      Real.exp ((globalSolution (massRatioParameter globalSolution κ₀)).u ‖x‖) * U x) ∧
    ∀ R : ℝ,
      TendstoUniformlyOn (fun n y => u (φ n) (ξ (φ n) i + δ (φ n) • y)) U atTop (closedBall 0 R) ∧
      TendstoUniformlyOn (fun n y => v (φ n) (ξ (φ n) i + δ (φ n) • y)) V atTop (closedBall 0 R) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (fun y => u (φ n) (ξ (φ n) i + δ (φ n) • y)))
        (fderiv ℝ U) atTop (closedBall 0 R) ∧
      TendstoUniformlyOn (fun n => fderiv ℝ (fun y => v (φ n) (ξ (φ n) i + δ (φ n) • y)))
        (fderiv ℝ V) atTop (closedBall 0 R)

/-- Further strictly increasing extraction keeps exactly the same two profiles. -/
theorem ActualBubbleLimitAt.subsequence {N : ℕ} {p κ : ℕ → ℝ} {κ₀ M : ℝ}
    {ξ : ℕ → Fin N → E} {z : ℕ → Fin N → ℝ × ℝ}
    {u v : ℕ → E → ℝ} {i : Fin N} {φ : ℕ → ℕ} {U V : E → ℝ}
    (h : ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ U V)
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ActualBubbleLimitAt p κ κ₀ M ξ z u v i (φ ∘ ψ) U V := by
  rcases h with ⟨hU, hV, hb, heU, heV, hl⟩
  refine ⟨hU, hV, hb, heU, heV, fun R => ?_⟩
  exact ⟨(hl R).1.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop,
    (hl R).2.1.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop,
    (hl R).2.2.1.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop,
    (hl R).2.2.2.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop⟩

/-- All finitely many literal manuscript centers have their actual entire
physical limits along one common strictly increasing subsequence. -/
theorem actual_projected_common_bubble_limit {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    {k₀ k₁ m l r ρ H Cg Cr σ B:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hσ:0≤2+σ) (hσ2:σ≤2) {χ:ℝ→ℝ} (hχb:∀s,|χ s|≤B)
    (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) :
    ∃P:ℝ,0<P ∧ ∀ (p κ:ℕ→ℝ) (κ₀:ℝ),
      Tendsto p atTop atTop → Tendsto κ atTop (𝓝 κ₀) → 0<κ₀ →
      (∀n,κ n∈Icc k₀ k₁) → (∀n,P≤p n) →
      ∀ (hp:∀n,1<p n) (hq:∀n,1<κ n*p n),
      ∀ (ξ:ℕ→Fin N→E), (∀n,ξ n∈K) →
      ∀ (z:ℕ→Fin N→ℝ×ℝ) (RU RV:ℕ→Fin N→E→ℝ),
      (∀n j,|(z n j).1|≤H ∧ |(z n j).2|≤H) →
      (∀n,ActualProjectionSpec hΩ hb hgraph (p n) (κ n) (hp n) (hq n)
        (ξ n) (z n) (RU n) (RV n)) →
      (∀n,matchingSystem (p n) (κ n) (canonicalRobin hΩ hb hgraph)
        (fun x y=>canonicalGreen hΩ hb hgraph (x,y)) (ξ n) (z n)=0) →
      (∀n i x,x∈ball (ξ n i) (3*ρ) →
        |actualErrorU hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|+
        |actualErrorV hΩ hb hgraph (p n) (κ n) (ξ n) (z n) i x|≤Cg*‖x-ξ n i‖) →
      (∀n i x,x∈ball (ξ n i) (3*ρ) →
        |localRemainderU hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RU n) i x|+
        |localRemainderV hΩ hb hgraph (p n) (κ n) (hp n) (hq n) (ξ n) (z n) (RV n) i x|≤
          Cr*(Real.exp (-(p n*concentrationRate (κ n))))^(m-2)/p n) →
      ∀(u v f g:ℕ→E→ℝ) (c:ℕ→Fin N×Fin 2→ℝ) (M:ℝ),0≤M →
      (∀n,ContDiffOn ℝ 1 (f n) Ω) → (∀n,ContDiffOn ℝ 1 (g n) Ω) →
      (∀n,ContinuousOn (f n) (closure Ω)) → (∀n,ContinuousOn (g n) (closure Ω)) →
      (∀n,ContinuousOn (u n) (closure Ω)) → (∀n,ContinuousOn (v n) (closure Ω)) →
      (∀n,IsH01Poisson Ω (fun x=>projectedPotentialU hΩ hb hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RV n) x*v n x+
        (f n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (u n)) →
      (∀n,IsH01Poisson Ω (fun x=>projectedPotentialV hΩ hb hgraph (p n) (κ n)
        (hp n) (hq n) (ξ n) (z n) (RU n) x*u n x+
        (g n x+matchedMultiplierSource χ (p n) (κ n) (ξ n) (z n) (c n) x)) (v n)) →
      (∀n x,x∈Ω→|u n x|+|v n x|≤M) →
      Tendsto (fun n=>
        starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (f n)+
        starGauge Ω (residualWeight σ (fun j=>Real.exp (-(p n*concentrationRate (κ n)+(z n j).1))) (ξ n)) (g n))
        atTop (𝓝 0) → Tendsto (fun n=>∑j,|c n j|) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U V : Fin N → E → ℝ,
        ∀ i : Fin N, ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ (U i) (V i) := by
  classical
  obtain ⟨P, hP, hex⟩ := actual_projected_bubble_limit hΩ hb hgraph hJ hk₀ hk hm
    hρ hH hCg hCr hK hinside hσ hσ2 hχb hχ hnear
  refine ⟨P, hP, ?_⟩
  intro p κ κ₀ hpl hκl hκ₀ hκI hpP hp hq ξ hξ z RU RV hz hspec hmatch herr hrem
    u v f g c M hM hf hg hfc hgc huc hvc hu hv hval hstar hc
  let R : Fin N → (ℕ → ℕ) → ((E → ℝ) × (E → ℝ)) → Prop :=
    fun i φ W => ActualBubbleLimitAt p κ κ₀ M ξ z u v i φ W.1 W.2
  have hstable : ∀ i φ W, R i φ W → ∀ ψ, StrictMono ψ → R i (φ ∘ ψ) W := by
    intro i φ W h ψ hψ
    exact h.subsequence ψ hψ
  have hextract : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ i : Fin N,
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ W : (E → ℝ) × (E → ℝ), R i (σ ∘ ψ) W := by
    intro σ hσmono i
    obtain ⟨U, V, ψ, hψ, hUV⟩ := hex (p ∘ σ) (κ ∘ σ) κ₀
      (hpl.comp hσmono.tendsto_atTop) (hκl.comp hσmono.tendsto_atTop) hκ₀
      (fun n => hκI (σ n)) (fun n => hpP (σ n))
      (fun n => hp (σ n)) (fun n => hq (σ n)) (ξ ∘ σ) (fun n => hξ (σ n))
      (z ∘ σ) (RU ∘ σ) (RV ∘ σ) (fun n => hz (σ n))
      (fun n => hspec (σ n)) (fun n => hmatch (σ n)) (fun n => herr (σ n))
      (fun n => hrem (σ n)) (u ∘ σ) (v ∘ σ) (f ∘ σ) (g ∘ σ) (c ∘ σ) M hM
      (fun n => hf (σ n)) (fun n => hg (σ n)) (fun n => hfc (σ n)) (fun n => hgc (σ n))
      (fun n => huc (σ n)) (fun n => hvc (σ n)) (fun n => hu (σ n)) (fun n => hv (σ n))
      (fun n => hval (σ n)) (hstar.comp hσmono.tendsto_atTop)
      (hc.comp hσmono.tendsto_atTop) i
    exact ⟨ψ, hψ, (U, V), hUV⟩
  obtain ⟨φ, hφ, hlimits⟩ := finite_common_subsequence R hstable hextract
  choose W hW using hlimits
  exact ⟨φ, hφ, fun i => (W i).1, fun i => (W i).2, hW⟩

end RadialPower.LinearInverse
