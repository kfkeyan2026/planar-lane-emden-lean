import PaperMorseZeroParameterCount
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

/-- Along the same actual scalar branch, at most N mutually energy-orthogonal
modes can have compact eigenvalues above a uniform large threshold. This is
a uniform spectral bound, with all physical normalization and tail estimates supplied. -/
theorem actual_uniform_large_mode_bound (D:Domain)
    (hb:Bornology.IsBounded D.region)
    (hg:∀x∈frontier D.region,C2GraphBoundaryAt D.region x)
    {α:ℝ≥0} (hholder:∀x∈frontier D.region,C2alphaGraphBoundaryAt α D.region x)
    (hα:0<α) (hα1:α<1)
    {N:ℕ} {k₀ k₁ ρ H Cg m η M Cc P l r σ:ℝ} {χ:ℝ→ℝ} {K:Set (Fin N→E)}
    (hJ:ExpansionParameterInterval k₀ k₁ m l r) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hσ:0<σ) (hm:2+σ < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg)
    (hη:0<η) (hM:0<M) (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆D.region)
    (hdisj:∀ξ∈K,Pairwise (fun i j=>Disjoint (ball (ξ i) (3*ρ)) (ball (ξ j) (3*ρ))))
    (A:(p:ℝ)→P≤p→ActualReducedFamily D.isOpen hb hg k₀ k₁ ρ H Cg m η M Cc p χ K)
    (Ξ:(p:ℝ)→P≤p→Icc k₀ k₁→K) (hin:SelectedInnerScale A Ξ)
    (p:ℕ→ℝ) (hp:∀n,P≤p n) (hp2:∀n,2≤p n) (hpt:Tendsto p atTop atTop)
    (κ:Icc k₀ k₁) (hκ:(κ:ℝ)=1) (Z:∀n,Solution D (p n) (p n))
    (hZ:∀n,EqOn (Z n).u ((A (p n) (hp n)).correctedU (κ,Ξ (p n) (hp n) κ)) (closure D.region) ∧
      EqOn (Z n).v ((A (p n) (hp n)).correctedV (κ,Ξ (p n) (hp n) κ)) (closure D.region))
    : ∃B:ℝ,∀ᶠn in atTop,¬∃(s:Fin (N+1)→Energy D.isOpen)(mu:Fin (N+1)→ℝ),
      (∀j,B < mu j) ∧(∀j,weightU D (Z n) (hp2 n) (s j)=mu j • s j) ∧
      (∀j,s j≠0) ∧(∀i j,i≠j→inner ℝ (s i) (s j)=0) := by
  classical
  by_contra h
  push Not at h
  have hbad:∀k:ℕ,∃n:ℕ,k≤n ∧∃(s:Fin (N+1)→Energy D.isOpen)(mu:Fin (N+1)→ℝ),
      (∀j,(k:ℝ)+2 < mu j) ∧(∀j,weightU D (Z n) (hp2 n) (s j)=mu j • s j) ∧
      (∀j,s j≠0) ∧(∀i j,i≠j→inner ℝ (s i) (s j)=0):=by
    intro k
    obtain ⟨n,hn,hnb⟩:=((h ((k:ℝ)+2)).and_eventually (eventually_ge_atTop k)).exists
    exact ⟨n,hnb,hn⟩
  choose ν hν s mu hmul he hs hort using hbad
  have hνt:Tendsto ν atTop atTop:=tendsto_atTop_mono hν tendsto_id
  have hmupos:∀j n,1 < mu n j:=by
    intro j n
    have hh:=hmul n j
    have hn:(0:ℝ)≤n:=Nat.cast_nonneg n
    linarith
  have hmut:∀j,Tendsto (fun n=>(mu n j)⁻¹) atTop (𝓝 0):=by
    intro j
    apply squeeze_zero (fun n : ℕ=>inv_nonneg.mpr (zero_lt_one.trans (hmupos j n)).le)
      (g:=fun n : ℕ=>((n:ℝ)+2)⁻¹)
    · intro n
      exact inv_anti₀ (by positivity) (hmul n j).le
    · exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hh:=actual_zero_parameter_family_card_le D hb hg hholder hα hα1 hJ hk₀ hk hσ hm hρ hH
    hCg hη hM hK hinside hdisj A Ξ hin (fun n=>p (ν n)) (fun n=>hp (ν n))
    (fun n=>hp2 (ν n)) (hpt.comp hνt) κ hκ (fun n=>Z (ν n)) (fun n=>hZ (ν n))
    (fun j n=>s n j) (fun j n=>mu n j) hmupos (fun j n=>he n j) (fun j n=>hs n j)
    hort hmut
  omega

end PlanarArxiv.GroundStateEnergy
