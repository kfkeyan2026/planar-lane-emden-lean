import PaperMorseActualCommonSpectrum
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
noncomputable section
open Set Filter Metric MeasureTheory
open scoped Topology NNReal BoundedContinuousFunction
namespace PlanarArxiv.GroundStateEnergy
open PlanarPDE PlanarPDE.NormalizedBoundary Construction BoundaryGeometry.HolderGeometry
open RadialPower
open RadialPower.Matching RadialPower.ReducedEquations RadialPower.ProjectedLinear
open RadialPower.LinearBarrier RadialPower.ProjectionCell RadialPower.Geometric
local notation "E" => PlanarPDE.Plane

/-- Every uniformly bounded unstable compact eigenvalue on the same actual
scalar construction has reciprocal tending to the threshold one. -/
theorem actual_bounded_spectral_parameter_tendsto_one (D:Domain)
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P l r σ:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    (hη:0<η) (hM:0<M) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (hin:SelectedInnerScale A Ξ)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region) ∧
      EqOn (Z n).v ((A (p n) (hp n)).correctedV (κ,Ξ (p n) (hp n) κ)) (closure D.region))
    (s:ℕ→Energy D.isOpen) (mu:ℕ→ℝ) (hmu:∀n,1 < mu n)
    (he:∀n,weightU D (Z n) (hp2 n) (s n)=mu n • s n) (hs:∀n,s n≠0)
    (R:ℝ) (hbound:∀n,mu n≤R) :
    Tendsto (fun n=>(mu n)⁻¹) atTop (𝓝 1) := by
  have hR:0<R:=(zero_lt_one.trans (hmu 0)).trans_le (hbound 0)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hn
  have hfreq:∃ᶠn in atTop,ε≤dist ((mu n)⁻¹) 1:=by
    simpa only [Filter.Frequently,not_le] using hn
  obtain ⟨ν,hν,hbad⟩:=extraction_of_frequently_atTop hfreq
  obtain ⟨v,_hv,_hvb,lam,_hlam,φ,hφ,U,hmt,hlim,_hU⟩:=
    actual_selected_common_spectral_limit D hb hg hholder hα hα1 hJ hk₀ hk hσ hm
      hρ hH hCg hη hM hK hinside A Ξ hin (fun n=>p (ν n)) (fun n=>hp (ν n))
      (fun n=>hp2 (ν n)) (hpt.comp hν.tendsto_atTop) κ hκ (fun n=>Z (ν n))
      (fun n=>hZ (ν n)) (fun n=>s (ν n)) (fun n=>mu (ν n)) (fun n=>hmu (ν n))
      (fun n=>he (ν n)) (fun n=>hs (ν n))
  have hlower:R⁻¹≤lam:=ge_of_tendsto hmt (Eventually.of_forall (fun n=>
    inv_anti₀ (zero_lt_one.trans (hmu (ν (φ n)))) (hbound (ν (φ n)))))
  have hlam1:lam=1:=hlim.elim (fun hz=>False.elim (by
    rw [hz] at hlower
    exact (not_le_of_gt (inv_pos.mpr hR)) hlower)) id
  rw [hlam1] at hmt
  obtain ⟨n,hn⟩:=(hmt.eventually (Metric.ball_mem_nhds 1 hε)).exists
  exact (not_lt_of_ge (hbad (φ n))) hn

end PlanarArxiv.GroundStateEnergy
