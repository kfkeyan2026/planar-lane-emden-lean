import TransportMatchedFarSource
import PaperTransportCanonicalCutoffBound
import ProjectionParameterShift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Metric
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Original finite-cell source derivatives outside their own core, along
the actual configuration cutoff transport and canonical matching branch. -/
theorem actual_canonical_far_source_transport {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2 < m)
    {K : Set (Fin n → Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations n Ω) {ρ : ℝ} (hρ : 0<ρ)
    (hsep : ∀ ξ ∈ K, ∀ i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {ζ : ℝ → ℝ} (hζabs : ∀ r≥0, |ζ r|≤1)
    (hζone : ∀ r, 0≤r → r≤13*ρ/4 → ζ r=1)
    (hζcut : ∀ r, 7*ρ/2≤r → ζ r=0) :
    let R := canonicalRobin hΩ hb hgraph
    let G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)
    ∃ (U : Set (Fin n → Plane)) (P C : ℝ),
      IsOpen U ∧ K⊆U ∧ closure U⊆admissibleConfigurations n Ω ∧ 0<P ∧ 0<C ∧
      ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ →
      ∃ (hp : 1<p) (hq : 1<κ*p) (z : (Fin n → Plane) → Fin n → ℝ×ℝ),
        ContDiffOn ℝ 1 z U ∧
        (∀ ξ ∈ U, ContDiffAt ℝ 1 z ξ ∧ matchingSystem p κ R G ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ R G ξ‖<1 ∧
          ∀ y : Fin n → ℝ×ℝ, ‖y-leadingConfiguration κ R G ξ‖≤1 →
            matchingSystem p κ R G ξ y=0 → y=z ξ) ∧
        ∀ ξ∈K, ∀ v : Fin n → Plane, ‖v‖≤1 → ∀ x∈Ω, ∀ j : Fin n, ρ≤‖x-ξ j‖ →
          let W := configurationTransportVelocity ζ ξ v x
          let cu := fun t : ℝ => matchedCellU p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)
          let cv := fun t : ℝ => matchedCellV p κ hp hq (ξ+t • v) (z (ξ+t • v)) j (x+t • W)
          |deriv (fun t=>(max (cv t) 0)^p) 0|+
            |deriv (fun t=>(max (cu t) 0)^(κ*p)) 0|≤C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  dsimp only
  have hR : ∀ ξ∈K, ∀ i, ContDiffAt ℝ 1 (canonicalRobin hΩ hb hgraph) (ξ i) := by
    intro ξ hξ i
    exact ((canonicalRobin_contDiffOn_one hΩ hb hgraph) (ξ i) ((hsub hξ).1 i)).contDiffAt
      (hΩ.mem_nhds ((hsub hξ).1 i))
  have hopen : IsOpen {y : Plane×Plane | y.1∈Ω ∧ y.2∈Ω ∧ y.1≠y.2} :=
    (hΩ.preimage continuous_fst).inter ((hΩ.preimage continuous_snd).inter
      (isOpen_ne_fun continuous_fst continuous_snd))
  have hG : ∀ ξ∈K, ∀ i j, i≠j → ContDiffAt ℝ 1 (canonicalGreen hΩ hb hgraph) (ξ i,ξ j) := by
    intro ξ hξ i j hij
    have hh := And.intro ((hsub hξ).1 i) (And.intro ((hsub hξ).1 j) ((hsub hξ).2 i j hij))
    exact ((canonicalGreen_contDiffOn_one hΩ hb hgraph) (ξ i,ξ j) hh).contDiffAt (hopen.mem_nhds hh)
  obtain ⟨A,hA,hlead⟩ := leadingConfiguration_uniform_C1 (k₁ := k₁)
    (G := fun x ξ => canonicalGreen hΩ hb hgraph (x,ξ)) hk₀ hK hR hG
  obtain ⟨U,Pc,Cc,hU,hKU,hUc,hPc,hCc,hcell⟩ :=
    actual_canonical_cutoff_transport_bound hΩ hb hgraph hk₀ hk hK hsub hρ hsep hζabs hζone hζcut
  obtain ⟨Pf,Cf,_hPf,hCf,hfar⟩ := uniform_matched_cell_far_source_transport hJ hk₀ hk hm
    (show 0≤A+1 by positivity) hCc.le hρ
  obtain ⟨Ps,_hPs,hshift⟩ := hJ.uniform_shift hk₀ hk (show 0≤A+1 by positivity)
  refine ⟨U,max Pc (max Pf Ps),Cf,hU,hKU,hUc,hPc.trans_le (le_max_left _ _),hCf,?_⟩
  intro p κ hpP hκ
  have hpc : Pc≤p := (le_max_left _ _).trans hpP
  have hpf : Pf≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hps : Ps≤p := (le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  obtain ⟨hp,hq,z,hzOn,hz,hcb⟩ := hcell p κ hpc hκ
  refine ⟨hp,hq,z,hzOn,hz,?_⟩
  intro ξ hξ v hv x hx j hxj
  let W := configurationTransportVelocity ζ ξ v x
  let L := physicalMatchingL p κ z j
  let Q : (Fin n → ℝ×ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj j)
  have hLD : DifferentiableAt ℝ L ξ := (Q.differentiableAt.comp ξ
    ((hz ξ (hKU hξ)).1.differentiableAt (by norm_num))).const_add (p*concentrationRate κ)
  have hpath : HasDerivAt (fun t : ℝ => ξ+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
  have hLcurve := hLD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp : ξ=ξ+(0:ℝ) • v)
  have hLbound := (hcb ξ hξ j).1
  have hDL : |fderiv ℝ L ξ v|≤Cc := by
    calc
      _ ≤ ‖fderiv ℝ L ξ‖*‖v‖ := (fderiv ℝ L ξ).le_opNorm v
      _ ≤ ‖fderiv ℝ L ξ‖ := mul_le_of_le_one_right (norm_nonneg _) hv
      _ ≤ Cc := by dsimp only [L]; nlinarith [sq_nonneg p,norm_nonneg (fderiv ℝ (physicalMatchingS p κ z j) ξ)]
  have hznorm : ‖z ξ‖≤A+1 := by
    have hh := norm_add_le (z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun a b => canonicalGreen hΩ hb hgraph (a,b)) ξ)
      (leadingConfiguration κ (canonicalRobin hΩ hb hgraph) (fun a b => canonicalGreen hΩ hb hgraph (a,b)) ξ)
    simp only [sub_add_cancel] at hh
    linarith [(hz ξ (hKU hξ)).2.2.1,(hlead κ hκ ξ hξ).1]
  have hell : |(z ξ j).1|≤A+1 := (norm_fst_le _).trans ((norm_le_pi_norm (z ξ) j).trans hznorm)
  have ht : |(z ξ j).2|≤A+1 := (norm_snd_le _).trans ((norm_le_pi_norm (z ξ) j).trans hznorm)
  have hs := hshift p κ (z ξ j).2 hps hκ ht
  obtain ⟨hprof,hprofbd,_hcu,_hcv,_hcbd⟩ := (hcb ξ hξ j).2 v hv x hx
  exact hfar p κ hpf hκ hp hq n (fun t => ξ+t • v) (fun t => z (ξ+t • v))
    (fun t => x+t • W) j 0 _ _ (by simpa using hell) (by simpa using hs)
    (by simpa using hxj) hLcurve hprof hDL hprofbd

end PlanarArxiv.Construction
