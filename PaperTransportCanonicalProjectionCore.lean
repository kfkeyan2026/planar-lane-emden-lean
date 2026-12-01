import PaperTransportCanonicalCutoffBound
import PaperTransportCanonicalErrorBound
import TransportMatchingBranchGerm
import PaperTransportMatchedProjectionCore
import ProjectionAmplitudeUniform

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Metric Filter
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The literal core projected sum on one canonical branch. Only the actual
local remainder derivative remains an upstream hypothesis; all matching,
cell, geometric-error, amplitude and cutoff-velocity estimates are derived. -/
theorem actual_canonical_core_projection_transport {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ : ℝ} (hk₀ : 0<k₀) (hk : k₀≤k₁)
    {K : Set (Fin n → Plane)} (hK : IsCompact K) {ρ : ℝ} (hρ : 0<ρ)
    (hinside : ∀ ξ ∈ K, ∀ i, ball (ξ i) (4*ρ) ⊆ Ω)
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
        ∀ ξ∈K, ∀ v : Fin n → Plane, ‖v‖≤1 → ∀ i : Fin n, ∀ x∈ball (ξ i) (3*ρ),
        ∀ RU RV : ℝ → Fin n → Plane → ℝ, ∀ Cr : ℝ, 0≤Cr →
          let W := configurationTransportVelocity ζ ξ v x
          let ru := fun t : ℝ => localRemainderU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) i (x+t • W)
          let rv := fun t : ℝ => localRemainderV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RV t) i (x+t • W)
          HasDerivAt ru (deriv ru 0) 0 → HasDerivAt rv (deriv rv 0) 0 →
          |deriv ru 0|+|deriv rv 0|≤Cr/p →
          let pu := fun t : ℝ => ∑j, matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) j (x+t • W)
          let pv := fun t : ℝ => ∑j, matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RV t) j (x+t • W)
          HasDerivAt pu (deriv pu 0) 0 ∧ HasDerivAt pv (deriv pv 0) 0 ∧
            |deriv pu 0|+|deriv pv 0|≤(C+Cr)/p := by
  dsimp only
  have hsub : K⊆admissibleConfigurations n Ω := by
    intro ξ hξ
    refine ⟨fun i => hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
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
  obtain ⟨Uc,Pc,Cc,hUc,hKUc,hUcc,hPc,hCc,hcell⟩ :=
    actual_canonical_cutoff_transport_bound hΩ hb hgraph hk₀ hk hK hsub hρ hsep hζabs hζone hζcut
  obtain ⟨Ue,Pe,Ce,hUe,hKUe,_hUec,_hPe,hCe,herror⟩ :=
    actual_canonical_geometric_transport_bound hΩ hb hgraph hk₀ hk hK hρ hinside hsep
  obtain ⟨Pa,D,H,_hPa,_hD,hH,hamp⟩ := actual_amplitudes_uniform_prefactors hk₀ hk
    (show (0:ℝ)≤1/2 by norm_num) (show 0≤A+1 by positivity)
  let P := max Pc (max Pe (max Pa (max 2 (2/k₀))))
  refine ⟨Uc∩Ue,P,Cc+H*(2*Cc+1)*(Ce*(3*ρ)),hUc.inter hUe,
    fun ξ hξ => ⟨hKUc hξ,hKUe hξ⟩,
    (closure_mono inter_subset_left).trans hUcc,hPc.trans_le (le_max_left _ _),by positivity,?_⟩
  intro p κ hpP hκ
  have hpc : Pc≤p := (le_max_left _ _).trans hpP
  have hpe : Pe≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpa : Pa≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hplast : max 2 (2/k₀)≤p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hp2 : 2≤p := (le_max_left _ _).trans hplast
  have hq2 : 2≤κ*p := by
    have hpk : 2/k₀≤p := (le_max_right _ _).trans hplast
    have hh : 2≤k₀*p := by simpa only [mul_comm] using (div_le_iff₀ hk₀).mp hpk
    nlinarith [mul_le_mul_of_nonneg_right hκ.1 (show 0≤p by linarith)]
  obtain ⟨hp,hq,z,hzOn,hz,hcb⟩ := hcell p κ hpc hκ
  obtain ⟨_hpe1,_hqe1,ze,_hzeOn,hze,heb⟩ := herror p κ hpe hκ
  refine ⟨hp,hq,z,hzOn.mono inter_subset_left,fun ξ hξ => hz ξ hξ.1,?_⟩
  intro ξ hξ v hv i x hx RU RV Cr hCr
  have hxnorm : ‖x-ξ i‖<3*ρ := by simpa only [mem_ball,dist_eq_norm] using hx
  have hW : configurationTransportVelocity ζ ξ v x=v i :=
    configurationTransportVelocity_on_core hρ (hsep ξ hξ) hζone hζcut v i hxnorm
  rw [hW]
  intro hru hrv hrb
  have he : ze =ᶠ[𝓝 ξ] z := canonical_matching_branches_eventuallyEq hUc hUe
    (hKUc hξ) (hKUe hξ) z ze (fun η hη => (hz η hη).2.2.2)
    (fun η hη => ⟨(hze η hη).2.2.1.le,(hze η hη).2.1⟩)
  have heu := matching_transport_germ (v := v) he
    (fun t η zz => actualErrorU hΩ hb hgraph p κ η zz i (x+t • v i))
  have hev := matching_transport_germ (v := v) he
    (fun t η zz => actualErrorV hΩ hb hgraph p κ η zz i (x+t • v i))
  obtain ⟨hdu,hdv,he0,he1⟩ := heb ξ hξ v hv i x hx
  rw [heu.deriv_eq,hev.deriv_eq] at he1
  simp only [zero_smul,add_zero] at he0
  rw [he.eq_of_nhds] at he0
  have hedu := hdu.congr_of_eventuallyEq heu.symm
  have hedv := hdv.congr_of_eventuallyEq hev.symm
  rw [heu.deriv_eq] at hedu
  rw [hev.deriv_eq] at hedv
  have hxΩ : x∈Ω := hinside ξ hξ i ((ball_subset_ball (by linarith)) hx)
  obtain ⟨hLbound,hcellrest⟩ := hcb ξ hξ i
  obtain ⟨_hprof,_hprofbd,hcu,hcv,hcbd⟩ := hcellrest v hv x hxΩ
  rw [hW] at hcu hcv hcbd
  let L := physicalMatchingL p κ z i
  let Q : (Fin n → ℝ×ℝ) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.proj i)
  have hLD : DifferentiableAt ℝ L ξ := (Q.differentiableAt.comp ξ
    ((hz ξ (hKUc hξ)).1.differentiableAt (by norm_num))).const_add (p*concentrationRate κ)
  have hpath : HasDerivAt (fun t : ℝ => ξ+t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add ξ
  have hLcurve := hLD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp : ξ=ξ+(0:ℝ) • v)
  have hDL : |fderiv ℝ L ξ v|≤Cc := by
    calc
      _ ≤ ‖fderiv ℝ L ξ‖*‖v‖ := (fderiv ℝ L ξ).le_opNorm v
      _ ≤ ‖fderiv ℝ L ξ‖ := mul_le_of_le_one_right (norm_nonneg _) hv
      _ ≤ Cc := by dsimp only [L]; nlinarith [sq_nonneg p,norm_nonneg (fderiv ℝ (physicalMatchingS p κ z i) ξ)]
  have hznorm : ‖z ξ‖≤A+1 := by
    have hh := norm_add_le (z ξ-leadingConfiguration κ (canonicalRobin hΩ hb hgraph)
      (fun a b => canonicalGreen hΩ hb hgraph (a,b)) ξ)
      (leadingConfiguration κ (canonicalRobin hΩ hb hgraph) (fun a b => canonicalGreen hΩ hb hgraph (a,b)) ξ)
    simp only [sub_add_cancel] at hh
    linarith [(hz ξ (hKUc hξ)).2.2.1,(hlead κ hκ ξ hξ).1]
  have hell : |(z ξ i).1|≤A+1 := (norm_fst_le _).trans ((norm_le_pi_norm (z ξ) i).trans hznorm)
  have hrate : concentrationRate κ≤1/2 := (concentrationRate_compact_bounds hk₀ hκ).2.2
  obtain ⟨_hp',_hq',_ha,_hb,_haD,_hbD,hAU,hAV⟩ := hamp p κ (concentrationRate κ) (z ξ i).1 hpa hκ hrate hell
  have hme : ∀ᶠ t : ℝ in 𝓝 0, matchingSystem p κ (canonicalRobin hΩ hb hgraph)
      (fun a b => canonicalGreen hΩ hb hgraph (a,b)) (ξ+t • v) (z (ξ+t • v))=0 := by
    have ht : Tendsto (fun t : ℝ => ξ+t • v) (𝓝 0) (𝓝 ξ) := by
      simpa using hpath.continuousAt.tendsto
    filter_upwards [ht.eventually (hUc.mem_nhds (hKUc hξ))] with t ht
    exact (hz _ ht).2.1
  have hE0 : |actualErrorU hΩ hb hgraph p κ ξ (z ξ) i x|+
      |actualErrorV hΩ hb hgraph p κ ξ (z ξ) i x|≤Ce*(3*ρ) := by
    simpa only [zero_smul,add_zero] using he0.trans (mul_le_mul_of_nonneg_left hxnorm.le hCe.le)
  have hE1 := he1.trans (mul_le_mul_of_nonneg_left hxnorm.le hCe.le)
  have hh := matched_projection_core_derivative_bound hΩ hb hgraph p κ hp hq ξ v
    (fun t => z (ξ+t • v)) RU RV i x hme _ _ _ _ _ _ _ hLcurve hcu hcv hedu hedv hru hrv
    hp2 hq2 hH.le hCc.le (show 0≤Ce*(3*ρ) by positivity) hCc.le hCr hDL
    (by simpa only [zero_smul,add_zero] using hAU)
    (by simpa only [zero_smul,add_zero] using hAV)
    (by simpa only [zero_smul,add_zero] using hE0) hE1 hcbd hrb
  exact hh

end PlanarArxiv.Construction
