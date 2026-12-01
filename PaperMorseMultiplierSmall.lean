import PaperMorsePhysicalMultiplierLimit
import PaperCoreLogBackground

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Metric
open scoped Topology NNReal ContDiff BoundedContinuousFunction
namespace PlanarArxiv.Construction
open BoundaryGeometry.HolderGeometry PlanarPDE.NormalizedBoundary RadialPower
open RadialPower.ReducedEquations RadialPower.ProjectionCell RadialPower.Geometric
open RadialPower.Matching RadialPower.LinearInverse
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem actual_multiplier_p_derivative_zero {N:ℕ} {Ω:Set E}
    (ho:IsOpen Ω) (hb:Bornology.IsBounded Ω) (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α:ℝ≥0} (hholder:∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x) (hα:0<α) (hα₁:α<1)
    {k₀ k₁ ρ H Cg m η M C l u:ℝ} {K:Set (Fin N→E)} {χ:ℝ→ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hH:0≤H) (hρ:0<ρ) (hCg:0≤Cg) (hm:2 < m) (hη:0<η) (hM:0≤M)
    (hK:IsCompact K) (hsub:K⊆admissibleConfigurations N Ω)
    (hχ:ContDiff ℝ 2 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1) (hχ01:∀s,χ s∈Icc (0:ℝ) 1)
    (hcut:∀s,2*ρ ≤ s → χ s=0) (hi:∀y∈K,∀i,ball (y i) (4*ρ)⊆Ω)
    (hsep:∀y∈K,∀i j,i≠j→Disjoint (ball (y i) (4*ρ)) (ball (y j) (4*ρ)))
    (p:ℕ→ℝ) (hp:Tendsto p atTop atTop)
    (A:∀n,ActualC1ReducedFamily ho hb hg k₀ k₁ ρ H Cg m η M C (p n) χ K)
    (G:ℕ→(closure Ω →ᵇ ℝ)→L[ℝ](closure Ω →ᵇ ℝ)) (B:∀n,NondegenerateActualFamily (A n) (G n) hχ)
    (κ:Icc k₀ k₁) (ξ:ℕ→K) (hin:∀n,(ξ n:Fin N→E)∈interior K)
    (hc:∀n,((A n).a (κ,ξ n)).c=0) {q:Fin N→E} (hξ:Tendsto (fun n=>(ξ n:Fin N→E)) atTop (𝓝 q))
    (v:Fin N→E) (i:Fin N) (j:Fin 2):
    Tendsto (fun n=>p n*(fderiv ℝ ((B n).T κ) (ξ n) v).2 (i,j)) atTop (𝓝 0):=by
  let d:=fun n=>(A n).d (κ,ξ n)
  let δ:=fun n=>Real.exp (-(p n*concentrationRate κ+((d n).z i).1))
  have hs:Tendsto δ atTop (𝓝 0):=by
    have hp':Tendsto (fun n=>(d n).p) atTop atTop:=by simpa only [d,(A _).hdp] using hp
    have hh:=ActualLinearBackground.cellScale_tendsto hk₀ d hp' i
    simpa only [ActualLinearBackground.cellScale,d,(A _).hdp,(A _).hdk,δ] using hh
  have hm:=actual_multiplier_derivative_limit ho hb hg hholder hα hα₁ hJ hk₀ hk hH hρ hCg
    hm hη hM hK hsub hχ hnear hχ01 hcut hi hsep p hp A G B κ ξ hin hc hξ v i j
  change Tendsto (fun n=>p n/δ n*(fderiv ℝ ((B n).T κ) (ξ n) v).2 (i,j)) _ _ at hm
  have he(n:ℕ):δ n*(p n/δ n*(fderiv ℝ ((B n).T κ) (ξ n) v).2 (i,j))=
      p n*(fderiv ℝ ((B n).T κ) (ξ n) v).2 (i,j):=by
    dsimp only [δ]
    field_simp [(Real.exp_pos _).ne']
  simpa only [he,zero_mul] using hs.mul hm

end PlanarArxiv.Construction
