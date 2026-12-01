import PaperMorseLocalSpectralBlowup
import LinearFiniteSubsequence
import LinearShrinkingCoreZero

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Finite diagonal extraction keeps every physical core and its actual
first derivatives on one and the same subsequence. -/
theorem scalar_common_spectral_blowup {N:ℕ} {Ω:Set E} {ρ lam:ℝ}
    (hρ:0<ρ) (u a:ℕ→E→ℝ) (ξ:ℕ→Fin N→E) (δ:ℕ→Fin N→ℝ) (μ:ℕ→ℝ)
    (hδ:∀n i,0<δ n i) (hδt:∀i,Tendsto (fun n=>δ n i) atTop (𝓝 0))
    (hμ:∀n,μ n∈Icc (0:ℝ) 1) (hμt:Tendsto μ atTop (𝓝 lam))
    (hball:∀n i,ball (ξ n i) ρ⊆Ω)
    (hu:∀n,ContDiffOn ℝ 2 (u n) Ω) (ha:∀n,ContinuousOn (a n) Ω)
    (he:∀n x,x∈Ω→-Laplacian.laplacian (u n) x=μ n*(a n x*u n x))
    (hval:∀n x,x∈Ω→|u n x|≤1)
    {A:E→ℝ} (hA:ContDiff ℝ 1 A)
    (hAl:∀i R,TendstoUniformlyOn (fun n y=>(δ n i)^2*a n (ξ n i+δ n i•y)) A atTop (closedBall 0 R)) :
    ∃φ:ℕ→ℕ,StrictMono φ ∧∃U:Fin N→E→ℝ,∀i,
      ContDiff ℝ 2 (U i) ∧(∀x,|U i x|≤1) ∧
      (∀x,-Laplacian.laplacian (U i) x=lam*(A x*U i x)) ∧
      ∀R:ℝ,TendstoUniformlyOn (fun n y=>u (φ n) (ξ (φ n) i+δ (φ n) i•y)) (U i) atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>u (φ n) (ξ (φ n) i+δ (φ n) i•y)))
          (fderiv ℝ (U i)) atTop (closedBall 0 R) := by
  classical
  let P:Fin N→(ℕ→ℕ)→(E→ℝ)→Prop:=fun i φ U=>
    ContDiff ℝ 2 U ∧(∀x,|U x|≤1) ∧
      (∀x,-Laplacian.laplacian U x=lam*(A x*U x)) ∧
      ∀R:ℝ,TendstoUniformlyOn (fun n y=>u (φ n) (ξ (φ n) i+δ (φ n) i•y)) U atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n=>fderiv ℝ (fun y=>u (φ n) (ξ (φ n) i+δ (φ n) i•y)))
          (fderiv ℝ U) atTop (closedBall 0 R)
  have hstable:∀i φ U,P i φ U→∀ψ,StrictMono ψ→P i (φ ∘ ψ) U:=by
    intro i φ U h ψ hψ
    exact ⟨h.1,h.2.1,h.2.2.1,fun R=>
      ⟨(h.2.2.2 R).1.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop,
       (h.2.2.2 R).2.seq_tendstoUniformlyOn ψ hψ.tendsto_atTop⟩⟩
  have hex:∀φ:ℕ→ℕ,StrictMono φ→∀i:Fin N,∃ψ:ℕ→ℕ,StrictMono ψ ∧∃U:E→ℝ,P i (φ ∘ ψ) U:=by
    intro φ hφ i
    obtain ⟨U,ψ,hψ,hU,hUb,hUe,hconv⟩:=scalar_local_spectral_blowup hρ
      (fun n=>u (φ n)) (fun n=>a (φ n)) (fun n=>ξ (φ n) i) (fun n=>δ (φ n) i) (μ ∘ φ)
      (fun n=>hδ (φ n) i) ((hδt i).comp hφ.tendsto_atTop) (fun n=>hμ (φ n))
      (hμt.comp hφ.tendsto_atTop) (fun n=>hball (φ n) i) (fun n=>hu (φ n)) (fun n=>ha (φ n))
      (fun n=>he (φ n)) (fun n=>hval (φ n)) hA
      (fun R=>(hAl i R).seq_tendstoUniformlyOn φ hφ.tendsto_atTop)
    exact ⟨ψ,hψ,U,hU,hUb,hUe,hconv⟩
  obtain ⟨φ,hφ,hP⟩:=finite_common_subsequence P hstable hex
  choose U hU using hP
  exact ⟨φ,hφ,U,hU⟩

/-- A fixed positive amount captured in some physical core cannot vanish
from every limit on a common finite-core subsequence. -/
theorem common_core_limit_nonzero {N:ℕ} (u:ℕ→E→ℝ) (ξ:ℕ→Fin N→E)
    (δ:ℕ→Fin N→ℝ) (hδ:∀n i,0<δ n i) (U:Fin N→E→ℝ) {R b:ℝ}
    (hb:0<b)
    (hcap:∀ᶠn in atTop,∃i:Fin N,∃x∈closedBall (ξ n i) (R*δ n i),b≤|u n x|)
    (hconv:∀i,TendstoUniformlyOn (fun n y=>u n (ξ n i+δ n i•y)) (U i) atTop (closedBall 0 R)) :
    ∃i:Fin N,U i≠fun _=>0 := by
  by_contra hn
  push Not at hn
  have hz:∀i,TendstoUniformlyOn (fun n y=>u n (ξ n i+δ n i•y)) (fun _=>0) atTop (closedBall 0 R):=by
    intro i
    simpa only [hn i] using hconv i
  have hsmall:=local_zero_gives_shrinking_core_zero δ hδ ξ u u R hz hz (2*b) (by positivity)
  obtain ⟨n,hncap,hnsmall⟩:=(hcap.and hsmall).exists
  obtain ⟨i,x,hx,hbval⟩:=hncap
  have hh:=hnsmall i x hx
  linarith

end PlanarArxiv.GroundStateEnergy
