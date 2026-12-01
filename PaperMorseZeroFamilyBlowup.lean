import PaperMorseCommonSpectralBlowup
import PaperMorseLiouvilleSpectrum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology
namespace PlanarArxiv.GroundStateEnergy
open RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A finite collection of bounded genuine spectral modes whose parameters
tend to zero has constant limits on every core on a single subsequence.
The given actual capture estimate retains a nonzero core vector for each mode. -/
theorem finite_zero_parameter_core_limits {N dM:ℕ} {Ω:Set E} {ρ R b:ℝ}
    (hρ:0<ρ) (hb:0<b)
    (v:Fin dM→ℕ→E→ℝ) (a:ℕ→E→ℝ) (ξ:ℕ→Fin N→E) (δ:ℕ→Fin N→ℝ)
    (lam:Fin dM→ℕ→ℝ)
    (hδ:∀n i,0<δ n i) (hδt:∀i,Tendsto (fun n=>δ n i) atTop (𝓝 0))
    (hlam:∀j n,lam j n∈Icc (0:ℝ) 1) (hlamt:∀j,Tendsto (lam j) atTop (𝓝 0))
    (hball:∀n i,ball (ξ n i) ρ⊆Ω)
    (hv:∀j n,ContDiffOn ℝ 2 (v j n) Ω) (ha:∀n,ContinuousOn (a n) Ω)
    (he:∀j n x,x∈Ω→-Laplacian.laplacian (v j n) x=lam j n*(a n x*v j n x))
    (hval:∀j n x,x∈Ω→|v j n x|≤1)
    {A:E→ℝ} (hA:ContDiff ℝ 1 A)
    (hAl:∀i r,TendstoUniformlyOn (fun n y=>(δ n i)^2*a n (ξ n i+δ n i•y))
      A atTop (closedBall 0 r))
    (hcap:∀j,∀ᶠn in atTop,∃i:Fin N,∃x∈closedBall (ξ n i) (R*δ n i),b≤|v j n x|) :
    ∃φ:ℕ→ℕ,StrictMono φ ∧∃c:Fin dM→Fin N→ℝ,
      (∀j,∃i,c j i≠0) ∧
      ∀j i r,TendstoUniformlyOn
        (fun n y=>v j (φ n) (ξ (φ n) i+δ (φ n) i•y)) (fun _=>c j i)
        atTop (closedBall 0 r) := by
  classical
  let P:Fin dM→(ℕ→ℕ)→(Fin N→E→ℝ)→Prop:=fun j φ U=>∀i,
    ContDiff ℝ 2 (U i) ∧(∀x,|U i x|≤1) ∧(∀x,-Laplacian.laplacian (U i) x=0) ∧
      ∀r,TendstoUniformlyOn (fun n y=>v j (φ n) (ξ (φ n) i+δ (φ n) i•y))
        (U i) atTop (closedBall 0 r)
  have hstable:∀j φ U,P j φ U→∀ψ,StrictMono ψ→P j (φ ∘ ψ) U:=by
    intro j φ U h ψ hψ i
    exact ⟨(h i).1,(h i).2.1,(h i).2.2.1,
      fun r=>((h i).2.2.2 r).seq_tendstoUniformlyOn ψ hψ.tendsto_atTop⟩
  have hex:∀φ:ℕ→ℕ,StrictMono φ→∀j:Fin dM,∃ψ:ℕ→ℕ,StrictMono ψ ∧∃U:Fin N→E→ℝ,P j (φ ∘ ψ) U:=by
    intro φ hφ j
    obtain ⟨ψ,hψ,U,hU⟩:=scalar_common_spectral_blowup hρ
      (fun n=>v j (φ n)) (fun n=>a (φ n)) (fun n=>ξ (φ n)) (fun n=>δ (φ n))
      (fun n=>lam j (φ n)) (fun n i=>hδ (φ n) i) (fun i=>(hδt i).comp hφ.tendsto_atTop)
      (fun n=>hlam j (φ n)) ((hlamt j).comp hφ.tendsto_atTop)
      (fun n=>hball (φ n)) (fun n=>hv j (φ n)) (fun n=>ha (φ n))
      (fun n=>he j (φ n)) (fun n=>hval j (φ n)) hA
      (fun i r=>(hAl i r).seq_tendstoUniformlyOn φ hφ.tendsto_atTop)
    refine ⟨ψ,hψ,U,fun i=>⟨(hU i).1,(hU i).2.1,?_,fun r=>((hU i).2.2.2 r).1⟩⟩
    simpa only [zero_mul] using (hU i).2.2.1
  obtain ⟨φ,hφ,hP⟩:=finite_common_subsequence P hstable hex
  choose U hU using hP
  have hconst:∀j i,∃c:ℝ,∀x,U j i x=c:=fun j i=>
    MorseSphere.bounded_liouville_zero_mode_constant (hU j i).1 (hU j i).2.1 (hU j i).2.2.1
  choose c hc using hconst
  refine ⟨φ,hφ,c,?_,?_⟩
  · intro j
    obtain ⟨i,hi⟩:=common_core_limit_nonzero (fun n=>v j (φ n)) (fun n=>ξ (φ n))
      (fun n=>δ (φ n)) (fun n i=>hδ (φ n) i) (U j) hb (hφ.tendsto_atTop.eventually (hcap j))
      (fun i=>(hU j i).2.2.2 R)
    refine ⟨i,fun hz=>hi ?_⟩
    funext x
    rw [hc j i x,hz]
  · intro j i r
    have hUi:U j i=fun _=>c j i:=funext (hc j i)
    simpa only [hUi] using (hU j i).2.2.2 r

end PlanarArxiv.GroundStateEnergy
