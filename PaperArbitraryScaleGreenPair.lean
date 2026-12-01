import PaperFiniteSuperlevelGreenLimit
import PaperGreenResidualGradient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter MeasureTheory PlanarPDE
open PlanarPDE.NormalizedBoundary PlanarPDE.CommonConcentration
open scoped Topology ENNReal BigOperators
namespace PlanarArxiv.Concentration
local notation "Plane" => PlanarPDE.Plane

/-- Genuine value, derivative and source convergence at an arbitrary scale.
The existence theorem below derives every field from actual source weak limits. -/
structure ScaledGreenPairData (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q s:ℕ→ℝ) (Z:∀n,Solution D (p n) (q n))
    (F:Finset (closure D.region)) (c d:closure D.region→ℝ) : Prop where
  source : ∀K:Set Plane,IsCompact K→K⊆closure D.region→(∀a∈F,(a:Plane)∉K)→
    ∀ε>0,∀ᶠn in atTop,∀x∈K∩D.region,
      |s n*((Z n).v x)^(p n)|<ε ∧ |s n*((Z n).u x)^(q n)|<ε
  values : ∀K:Set Plane,IsCompact K→K⊆closure D.region→(∀a∈F,(a:Plane)∉K)→
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      |s n*(Z n).u x-∑a∈F,c a*Perron.green D hg x a|<ε ∧
      |s n*(Z n).v x-∑a∈F,d a*Perron.green D hg x a|<ε
  gradient : ∀K:Set Plane,IsCompact K→K⊆D.region→(∀a∈F,(a:Plane)∉K)→
    ∀ε>0,∀ᶠn in atTop,∀x∈K,
      ‖fderiv ℝ (fun y=>s n*(Z n).u y-∑a∈F,c a*Perron.green D hg y a) x‖<ε ∧
      ‖fderiv ℝ (fun y=>s n*(Z n).v y-∑a∈F,d a*Perron.green D hg y a) x‖<ε

theorem scaled_finite_green_pair_convergence (D:Domain)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    (p q s:ℕ→ℝ) (hp:∀n,0<p n) (hq:∀n,0<q n) (hs:∀n,0 ≤ s n)
    (Z:∀n,Solution D (p n) (q n))
    (α β:FiniteMeasure (closure D.region))
    (hα:Tendsto (fun n=>Real.toNNReal (s n) • domainPowerClosureFinite D (Z n).v
      (Z n).continuous_v (p n) (hp n)) atTop (𝓝 α))
    (hβ:Tendsto (fun n=>Real.toNNReal (s n) • domainPowerClosureFinite D (Z n).u
      (Z n).continuous_u (q n) (hq n)) atTop (𝓝 β))
    (F:Finset (closure D.region)) (hF:∀a∈F,(a:Plane)∈D.region)
    (c d:closure D.region→ℝ) (hc:∀a∈F,0 ≤ c a) (hd:∀a∈F,0 ≤ d a)
    (hαa:(α:Measure (closure D.region))=∑a∈F,ENNReal.ofReal (c a) • Measure.dirac a)
    (hβa:(β:Measure (closure D.region))=∑a∈F,ENNReal.ofReal (d a) • Measure.dirac a)
    (hsmall:∀K:Set Plane,IsCompact K→K⊆closure D.region→(∀a∈F,(a:Plane)∉K)→
      ∀ε>0,∀ᶠn in atTop,∀x∈K∩D.region,
        |s n*((Z n).v x)^(p n)|<ε ∧ |s n*((Z n).u x)^(q n)|<ε) :
    ScaledGreenPairData D hg p q s Z F c d := by
  have hval (K:Set Plane) (hK:IsCompact K) (hKD:K⊆closure D.region) (hKF:∀a∈F,(a:Plane)∉K) :
      ∀ε>0,∀ᶠn in atTop,∀x∈K,
        |s n*(Z n).u x-∑a∈F,c a*Perron.green D hg x a|<ε ∧
        |s n*(Z n).v x-∑a∈F,d a*Perron.green D hg x a|<ε := by
    have hu := scaled_solution_atomic_green_values D hg p q s hp hq hs Z α hα F hF c hc hαa (by
      intro T hT hTD hTF ε hε
      filter_upwards [hsmall T hT hTD hTF ε hε] with n hn x hx
      exact (le_abs_self _).trans (hn x hx).1.le) hK hKD hKF
    have hv := scaled_solution_atomic_green_values D hg q p s hq hp hs (fun n=>(Z n).exchange)
      β hβ F hF d hd hβa (by
      intro T hT hTD hTF ε hε
      filter_upwards [hsmall T hT hTD hTF ε hε] with n hn x hx
      exact (le_abs_self _).trans (hn x hx).2.le) hK hKD hKF
    intro ε hε
    filter_upwards [hu ε hε,hv ε hε] with n hn hm x hx
    exact ⟨hn x hx,hm x hx⟩
  refine ⟨hsmall,hval,?_⟩
  intro K hK hKD hKF ε hε
  have hu := solution_green_residual_interior_gradient D hg F Subtype.val c hF p q s Z
    (by
      intro T hT hTD hTF δ hδ
      filter_upwards [hval T hT (hTD.trans subset_closure) hTF δ hδ] with n hn x hx
      exact (hn x hx).1)
    (by
      intro T hT hTD hTF δ hδ
      filter_upwards [hsmall T hT (hTD.trans subset_closure) hTF δ hδ] with n hn x hx
      exact (hn x ⟨hx,hTD hx⟩).1) hK hKD hKF ε hε
  have hv := solution_green_residual_interior_gradient D hg F Subtype.val d hF q p s
    (fun n=>(Z n).exchange) (by
      intro T hT hTD hTF δ hδ
      filter_upwards [hval T hT (hTD.trans subset_closure) hTF δ hδ] with n hn x hx
      exact (hn x hx).2)
    (by
      intro T hT hTD hTF δ hδ
      filter_upwards [hsmall T hT (hTD.trans subset_closure) hTF δ hδ] with n hn x hx
      exact (hn x ⟨hx,hTD hx⟩).2) hK hKD hKF ε hε
  filter_upwards [hu,hv] with n hn hm x hx
  exact ⟨hn x hx,hm x hx⟩

end PlanarArxiv.Concentration
