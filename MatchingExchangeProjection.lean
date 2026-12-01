import MatchingExchangePhysicalProfiles
import MatchingExchangeActualMatching
import ProjectionWeakVariationalPoisson

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory RadialShooting
open scoped Topology
namespace RadialPower.MatchingExchange
open ProjectionCell ProjectionWeak
local notation "E" => EuclideanSpace ℝ (Fin 2)

def canonicalPhysicalU {p q s : ℝ} (a : PowerSolution p q s) (L : ℝ) (ξ : E) : E→ℝ :=
  fun x=>(amplitudeU p q L/q)*(q+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖))
def canonicalPhysicalV {p q s : ℝ} (a : PowerSolution p q s) (L : ℝ) (ξ : E) : E→ℝ :=
  fun x=>(amplitudeV p q L/p)*(p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))

theorem canonical_physical_cells_exchange {p q s : ℝ}
    (hp : 1<p) (hq : 1<q) (hs : -q<s) (a : PowerSolution p q s) (L : ℝ) (ξ : E) :
    let C:=1+s/q
    let D:=C^((q+1)/(p+1))
    let τ:=C^(-(p*q-1)/(2*(p+1)))
    ∀b : PowerSolution q p (p*(D⁻¹-1)),
      canonicalPhysicalU b (L-Real.log τ) ξ=canonicalPhysicalV a L ξ ∧
      canonicalPhysicalV b (L-Real.log τ) ξ=canonicalPhysicalU a L ξ := by
  let C:=1+s/q
  let D:=C^((q+1)/(p+1))
  let τ:=C^(-(p*q-1)/(2*(p+1)))
  dsimp only
  intro b
  have ht : 0<τ := (exchange_factors hp hq hs).2.2.1
  have he : Real.exp (-(L-Real.log τ))=τ*Real.exp (-L) := by
    rw [neg_sub,sub_eq_add_neg,Real.exp_add,Real.exp_log ht]
  have hA := actual_amplitudes_exchange hp hq hs L
  have hf := actual_physical_profiles_exchange (A:=amplitudeU p q L) (B:=amplitudeV p q L)
    hp hq hs (Real.exp_pos (-L)) a ξ b
  change amplitudeU q p (L-Real.log τ)=amplitudeV p q L*D ∧
    amplitudeV q p (L-Real.log τ)=amplitudeU p q L*C at hA
  change (fun x:E=>(amplitudeU q p (L-Real.log τ)/p)*
      (p+b.u ((Real.exp (-(L-Real.log τ)))⁻¹*‖x-ξ‖)))=
    (fun x:E=>(amplitudeV p q L/p)*(p+a.v ((Real.exp (-L))⁻¹*‖x-ξ‖))) ∧
    (fun x:E=>(amplitudeV q p (L-Real.log τ)/q)*
      (q+b.v ((Real.exp (-(L-Real.log τ)))⁻¹*‖x-ξ‖)))=
    (fun x:E=>(amplitudeU p q L/q)*(q+a.u ((Real.exp (-L))⁻¹*‖x-ξ‖)))
  rw [he,hA.1,hA.2]
  exact hf

/-- Genuine variational Dirichlet projections exist and exchange with the
physical profiles. Every other variational projection has the same a.e.
representative; no projection identity or source bound is assumed. -/
theorem actual_dirichlet_projections_exchange {Ω : Set E}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {p q s : ℝ} (hp : 1<p) (hq : 1<q) (hs : -q<s)
    (a : PowerSolution p q s) (L : ℝ) (ξ : E) :
    let C:=1+s/q
    let D:=C^((q+1)/(p+1))
    let τ:=C^(-(p*q-1)/(2*(p+1)))
    ∀b : PowerSolution q p (p*(D⁻¹-1)),∃PU PV:E→ℝ,
      IsH01Poisson Ω (fun x=>(max (canonicalPhysicalV a L ξ x) 0)^p) PU ∧
      IsH01Poisson Ω (fun x=>(max (canonicalPhysicalU a L ξ x) 0)^q) PV ∧
      IsH01Poisson Ω (fun x=>(max (canonicalPhysicalV b (L-Real.log τ) ξ x) 0)^q) PV ∧
      IsH01Poisson Ω (fun x=>(max (canonicalPhysicalU b (L-Real.log τ) ξ x) 0)^p) PU ∧
      ∀PU' PV':E→ℝ,
        IsH01Poisson Ω (fun x=>(max (canonicalPhysicalV b (L-Real.log τ) ξ x) 0)^q) PU' →
        IsH01Poisson Ω (fun x=>(max (canonicalPhysicalU b (L-Real.log τ) ξ x) 0)^p) PV' →
        PU'=ᵐ[volume.restrict Ω]PV ∧ PV'=ᵐ[volume.restrict Ω]PU := by
  dsimp only
  intro b
  obtain ⟨PU,PV,hU,hV,_hu,_hv⟩ := actual_physical_cells_variational_projection hΩ hb a hp hq L ξ
  have he := canonical_physical_cells_exchange hp hq hs a L ξ b
  refine ⟨PU,PV,hU,hV,?_,?_,?_⟩
  · rw [he.2]
    exact hV
  · rw [he.1]
    exact hU
  · intro PU' PV' hU' hV'
    rw [he.2] at hU'
    rw [he.1] at hV'
    exact ⟨hU'.ae_unique hΩ hb hV,hV'.ae_unique hΩ hb hU⟩

end RadialPower.MatchingExchange
