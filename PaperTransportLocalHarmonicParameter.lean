import PaperTransportHarmonicC1Parameter

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Harmonic transport is local in the parameter. This transfers the
actual value and boundary first-jet derivatives back to the given H. -/
theorem local_harmonic_C1_parameter_derivative
    {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ∃ C:ℝ,0 < C ∧ ∀ (F:ℝ→E→ℝ) (D:E→ℝ) (H:ℝ→E→ℝ),
      (∀t,ContDiff ℝ 2 (F t)) → ContDiff ℝ 2 D →
      (∀ᶠ t in 𝓝 (0:ℝ),IsWeakHarmonic Ω (H t) ∧
        DeGiorgi.MemH01 (fun x=>H t x-F t x) Ω ∧ ContDiffOn ℝ 1 (H t) (closure Ω)) →
      (∀ε:ℝ,0 < ε → ∀ᶠ t in 𝓝 (0:ℝ),∀x∈closure Ω,∀n:ℕ,n≤2 →
        ‖iteratedFDeriv ℝ n (fun y=>F t y-F 0 y-t*D y) x‖≤ε*|t|) →
      ∃ HD:E→ℝ,IsWeakHarmonic Ω HD ∧
        DeGiorgi.MemH01 (fun x=>HD x-D x) Ω ∧
        ContDiffOn ℝ 1 HD (closure Ω) ∧ EqOn HD D (frontier Ω) ∧
        (∀M:ℝ,0≤M → (∀x∈closure Ω,∀n:ℕ,n≤2 → ‖iteratedFDeriv ℝ n D x‖≤M) →
          ∀x∈closure Ω,|HD x|+‖fderivWithin ℝ HD (closure Ω) x‖≤C*M) ∧
        ∀x∈closure Ω,HasDerivAt (fun t=>H t x) (HD x) 0 ∧
          HasDerivAt (fun t=>fderivWithin ℝ (H t) (closure Ω) x)
            (fderivWithin ℝ HD (closure Ω) x) 0 := by
  classical
  obtain ⟨C,hC,hmain⟩ := harmonic_C1_parameter_derivative_of_two_jet_taylor hΩ hb hgraph
  refine ⟨C,hC,?_⟩
  intro F D H hF hD hlocal hTaylor
  let good:=fun t:ℝ=>IsWeakHarmonic Ω (H t) ∧
    DeGiorgi.MemH01 (fun x=>H t x-F t x) Ω ∧ ContDiffOn ℝ 1 (H t) (closure Ω)
  have hgood0 : good 0 := hlocal.self_of_nhds
  let Ft:=fun t:ℝ=>if good t then F t else F 0
  let Ht:=fun t:ℝ=>if good t then H t else H 0
  have hFt (t:ℝ) : ContDiff ℝ 2 (Ft t) := by
    by_cases ht:good t
    · simpa only [Ft,if_pos ht] using hF t
    · simpa only [Ft,if_neg ht] using hF 0
  have hHt (t:ℝ) : IsWeakHarmonic Ω (Ht t) ∧
      DeGiorgi.MemH01 (fun x=>Ht t x-Ft t x) Ω ∧ ContDiffOn ℝ 1 (Ht t) (closure Ω) := by
    by_cases ht:good t
    · simpa only [Ht,Ft,if_pos ht] using ht
    · simpa only [Ht,Ft,if_neg ht] using hgood0
  have hTaylor' : ∀ε:ℝ,0 < ε → ∀ᶠ t in 𝓝 (0:ℝ),∀x∈closure Ω,∀n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (Ft t-Ft 0-(t-0) • D) x‖≤ε*|t-0| := by
    intro ε hε
    filter_upwards [hlocal,hTaylor ε hε] with t ht hT
    change good t at ht
    simpa only [Ft,if_pos ht,if_pos hgood0,sub_zero,Pi.sub_def,Pi.smul_def,smul_eq_mul] using hT
  obtain ⟨HD,hDw,hDt,hD1,hDb,hDbound,hDer⟩ := hmain Ft D Ht 0 hFt hD
    (fun t=>(hHt t).1) (fun t=>(hHt t).2.1) (fun t=>(hHt t).2.2) hTaylor'
  refine ⟨HD,hDw,hDt,hD1,hDb,hDbound,?_⟩
  have heq : H=ᶠ[𝓝 (0:ℝ)] Ht := by
    filter_upwards [hlocal] with t ht
    change good t at ht
    simp only [Ht,if_pos ht]
  intro x hx
  refine ⟨(hDer x hx).1.congr_of_eventuallyEq ?_,(hDer x hx).2.congr_of_eventuallyEq ?_⟩
  · exact heq.mono (fun t ht=>congrFun ht x)
  · exact heq.mono (fun t ht=>congrArg (fun f:E→ℝ=>fderivWithin ℝ f (closure Ω) x) ht)

end PlanarArxiv.Construction
