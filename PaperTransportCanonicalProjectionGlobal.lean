import PaperTransportCanonicalProjectionCore
import PaperTransportCanonicalExteriorLeading
import PaperTransportCanonicalPhysicalTail
import PaperTransportActualLocalRemainder
import PaperTransportActualExteriorTail
import PaperTransportExteriorLeadingIdentity
import GeometricUniformRemainder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open scoped NNReal
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open Set Metric Filter
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open Geometric MatchingGreen ProjectionCell ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Global transport of the literal matched projected sum on one canonical
branch. All finite profiles, tails, Green coefficients and core errors are
internal. The remaining explicit upstream datum is the value/derivative bound
for the same harmonic remainders, not a bound on the projected sum. -/
theorem actual_canonical_global_projection_from_harmonic {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x ∈ frontier Ω, C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2 < m)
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
        ∀ ξ∈K, ∀ v : Fin n → Plane, ‖v‖≤1 → ∀ x∈Ω,
        ∀ RU RV : ℝ → Fin n → Plane → ℝ, ∀ Cr : ℝ, 0≤Cr →
          let W := configurationTransportVelocity ζ ξ v x
          let ru := fun j t => RU t j (x+t • W)
          let rv := fun j t => RV t j (x+t • W)
          (∀ j, HasDerivAt (ru j) (deriv (ru j) 0) 0) →
          (∀ j, HasDerivAt (rv j) (deriv (rv j) 0) 0) →
          (∀ j, |ru j 0|+|rv j 0|+|deriv (ru j) 0|+|deriv (rv j) 0|≤Cr/p) →
          let pu := fun t : ℝ => ∑j, matchedProjectionU hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RU t) j (x+t • W)
          let pv := fun t : ℝ => ∑j, matchedProjectionV hΩ hb hgraph p κ hp hq (ξ+t • v) (z (ξ+t • v)) (RV t) j (x+t • W)
          HasDerivAt pu (deriv pu 0) 0 ∧ HasDerivAt pv (deriv pv 0) 0 ∧
            |deriv pu 0|+|deriv pv 0|≤C*(1+Cr)/p := by
  dsimp only
  have hsub : K⊆admissibleConfigurations n Ω := by
    intro ξ hξ
    refine ⟨fun i => hinside ξ hξ i (mem_ball_self (by positivity)),?_⟩
    intro i j hij he
    exact Set.disjoint_left.mp (hsep ξ hξ i j hij) (mem_ball_self (by positivity))
      (he ▸ mem_ball_self (by positivity))
  obtain ⟨Uc,Pc,Cc,hUc,hKUc,hUcc,hPc,hCc,hcore⟩ :=
    actual_canonical_core_projection_transport hΩ hb hgraph hk₀ hk hK hρ hinside hsep hζabs hζone hζcut
  obtain ⟨Ug,Pg,Cg,hUg,hKUg,_hUgc,_hPg,hCg,hgreen⟩ :=
    actual_canonical_exterior_leading_transport_bound hΩ hb hgraph hholder hα₀ hα₀1 hk₀ hk hK hsub hρ hζabs
  obtain ⟨Ut,Pt,Ct,hUt,hKUt,_hUtc,_hPt,hCt,htail⟩ :=
    actual_canonical_physical_tail_transport_bound (B := (n:ℝ)) hΩ hb hgraph hJ hk₀ hk hm hρ
      (by positivity) hK hsub
  let C := Cc+Cg+n*Ct+(n+1)
  refine ⟨Uc∩(Ug∩Ut),max Pc (max Pg Pt),C,hUc.inter (hUg.inter hUt),
    fun ξ hξ => ⟨hKUc hξ,hKUg hξ,hKUt hξ⟩,
    (closure_mono inter_subset_left).trans hUcc,hPc.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ hpP hκ
  have hpc : Pc≤p := (le_max_left _ _).trans hpP
  have hpg : Pg≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hpt : Pt≤p := (le_max_right _ _).trans ((le_max_right _ _).trans hpP)
  obtain ⟨hp,hq,z,hzOn,hz,hcb⟩ := hcore p κ hpc hκ
  obtain ⟨_hpg1,_hqg1,zg,_hzgOn,hzg,hgb⟩ := hgreen p κ hpg hκ
  obtain ⟨_hpt1,_hqt1,zt,_hztOn,hzt,htb⟩ := htail p κ hpt hκ
  refine ⟨hp,hq,z,hzOn.mono inter_subset_left,fun ξ hξ => hz ξ hξ.1,?_⟩
  intro ξ hξ v hv x hx RU RV Cr hCr hru hrv hrb
  let W := configurationTransportVelocity ζ ξ v x
  let X := fun t : ℝ => x+t • W
  let path := fun t : ℝ => ξ+t • v
  have hpath : Continuous path := by dsimp [path]; fun_prop
  have hX : Continuous X := by dsimp [X]; fun_prop
  have het : zt =ᶠ[𝓝 ξ] z := canonical_matching_branches_eventuallyEq hUc hUt
    (hKUc hξ) (hKUt hξ) z zt (fun η hη => (hz η hη).2.2.2)
    (fun η hη => ⟨(hzt η hη).2.2.1.le,(hzt η hη).2.1⟩)
  let tu := fun j t => physicalRemainderU (matchedProfile p κ (z (path t) j).2 hp hq)
    (z (path t) j).1 (path t j) (X t)
  let tv := fun j t => physicalRemainderV (matchedProfile p κ (z (path t) j).2 hp hq)
    (z (path t) j).1 (path t j) (X t)
  have htailbound (j : Fin n) (hfar : ρ≤‖x-ξ j‖) :
      HasDerivAt (tu j) (deriv (tu j) 0) 0 ∧ HasDerivAt (tv j) (deriv (tv j) 0) 0 ∧
      |tu j 0|+|tv j 0|+|deriv (tu j) 0|+|deriv (tv j) 0|≤Ct/p := by
    obtain ⟨hdu,hdv,hbnd⟩ := htb ξ hξ j v hv x W hfar
      (configurationTransportVelocity_norm_le hζabs ξ v hv x)
    have heu := matching_transport_germ (v := v) het
      (fun t η zz => physicalRemainderU (matchedProfile p κ (zz j).2 hp hq) (zz j).1 (η j) (X t))
    have hev := matching_transport_germ (v := v) het
      (fun t η zz => physicalRemainderV (matchedProfile p κ (zz j).2 hp hq) (zz j).1 (η j) (X t))
    have hdu' := hdu.congr_of_eventuallyEq heu.symm
    have hdv' := hdv.congr_of_eventuallyEq hev.symm
    rw [heu.deriv_eq] at hdu'
    rw [hev.deriv_eq] at hdv'
    refine ⟨hdu',hdv',?_⟩
    have hbnd' : |tu j 0|+|tv j 0|+|deriv (tu j) 0|+|deriv (tv j) 0|≤
        Ct*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
      have hu0 := congrArg abs heu.eq_of_nhds
      have hv0 := congrArg abs hev.eq_of_nhds
      have hud := congrArg abs heu.deriv_eq
      have hvd := congrArg abs hev.deriv_eq
      change |tu j 0|+|tv j 0|+|deriv (tu j) 0|+|deriv (tv j) 0|≤_
      linarith [hbnd,hu0,hv0,hud,hvd]
    have hrate : 0≤concentrationRate κ := by
      unfold concentrationRate
      have hκ0 := hk₀.trans_le hκ.1
      positivity
    have he1 : Real.exp (-(p*concentrationRate κ))≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hrpow : (Real.exp (-(p*concentrationRate κ)))^(m-2)≤1 :=
      Real.rpow_le_one (Real.exp_pos _).le he1 (by linarith)
    exact hbnd'.trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hCt.le hrpow) (by linarith))
  have hnear (j : Fin n) (hfar : ρ≤‖x-ξ j‖) :
      ∀ᶠ t : ℝ in 𝓝 0, path t j∈Ω ∧ X t≠path t j := by
    have hi : ∀ᶠ t : ℝ in 𝓝 0, path t j∈Ω := by
      have hh : ContinuousAt (fun t => path t j) 0 := ((continuous_apply j).comp hpath).continuousAt
      have hh' : Tendsto (fun t => path t j) (𝓝 0) (𝓝 (ξ j)) := by
        simpa only [path,zero_smul,add_zero] using hh.tendsto
      exact hh'.eventually (hΩ.mem_nhds ((hsub hξ).1 j))
    have hn : x≠ξ j := by intro he; simp only [he,sub_self,norm_zero] at hfar; linarith
    have hd : Continuous (fun t => X t-path t j) := hX.sub ((continuous_apply j).comp hpath)
    have hj : ∀ᶠ t : ℝ in 𝓝 0, X t-path t j≠0 := by
      have hh : ContinuousAt (fun t => X t-path t j) 0 := hd.continuousAt
      have hh' : Tendsto (fun t => X t-path t j) (𝓝 0) (𝓝 (x-ξ j)) := by
        simpa only [X,path,zero_smul,add_zero] using hh.tendsto
      exact hh'.eventually (isOpen_compl_singleton.mem_nhds (show x-ξ j≠0 from sub_ne_zero.mpr hn))
    filter_upwards [hi,hj] with t ht ht'
    exact ⟨ht,sub_ne_zero.mp ht'⟩
  by_cases hcase : ∃ i : Fin n, x∈ball (ξ i) (3*ρ)
  · obtain ⟨i,hxi⟩ := hcase
    have hfar := (separated_local_ball hρ ξ (hinside ξ hξ) (hsep ξ hξ) i hxi).2
    have hnear' : ∀ᶠ t : ℝ in 𝓝 0, ∀j∈Finset.univ.erase i, path t j∈Ω ∧ X t≠path t j := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j∈Finset.univ.erase i
      · exact (hnear j (hfar j hj)).mono (fun _ hh _ => hh)
      · exact Filter.Eventually.of_forall (fun _ hh => (hj hh).elim)
    have hh := local_remainder_transport_from_tail_and_harmonic hΩ hb hgraph p κ hp hq path
      (fun t => z (path t)) RU RV X i 0 hCr hCt.le (show 0≤1/p by positivity) hnear'
      (fun j => (hru j).differentiableAt) (fun j => (hrv j).differentiableAt)
      (fun j hj => (htailbound j (hfar j hj)).1.differentiableAt)
      (fun j hj => (htailbound j (hfar j hj)).2.1.differentiableAt)
      (fun j => by simpa only [div_eq_mul_inv,one_mul] using hrb j)
      (fun j hj => by simpa only [div_eq_mul_inv,one_mul] using (htailbound j (hfar j hj)).2.2)
    have hR : 0≤Cr+n*(Ct+Cr) := by positivity
    have hg := hcb ξ hξ v hv i x hxi RU RV (Cr+n*(Ct+Cr)) hR hh.1 hh.2.1
      (by simpa only [div_eq_mul_inv,one_mul] using hh.2.2.2)
    refine ⟨hg.1,hg.2.1,hg.2.2.trans ?_⟩
    apply div_le_div_of_nonneg_right _ (by linarith)
    dsimp [C]
    nlinarith [mul_nonneg (show 0≤Cc+Cg+n*Ct by positivity) hCr]
  · have hfar : ∀ j,ρ≤‖x-ξ j‖ := by
      intro j
      have hh : x∉ball (ξ j) (3*ρ) := fun hh => hcase ⟨j,hh⟩
      have hh' : 3*ρ≤‖x-ξ j‖ := by simpa only [mem_ball,dist_eq_norm,not_lt] using hh
      linarith
    have heg : zg =ᶠ[𝓝 ξ] z := canonical_matching_branches_eventuallyEq hUc hUg
      (hKUc hξ) (hKUg hξ) z zg (fun η hη => (hz η hη).2.2.2)
      (fun η hη => ⟨(hzg η hη).2.2.1.le,(hzg η hη).2.1⟩)
    obtain ⟨hgu,hgv,_hg0,hg1⟩ := hgb ξ hξ v hv x hx hfar
    have hegu := matching_transport_germ (v := v) heg
      (fun t η zz => actualLeadingGreenU hΩ hb hgraph p κ η zz (X t))
    have hegv := matching_transport_germ (v := v) heg
      (fun t η zz => actualLeadingGreenV hΩ hb hgraph p κ η zz (X t))
    have hgu' := hgu.congr_of_eventuallyEq hegu.symm
    have hgv' := hgv.congr_of_eventuallyEq hegv.symm
    rw [hegu.deriv_eq] at hgu'
    rw [hegv.deriv_eq] at hgv'
    rw [hegu.deriv_eq,hegv.deriv_eq] at hg1
    have hnear' : ∀ᶠ t : ℝ in 𝓝 0, ∀j, path t j∈Ω ∧ X t≠path t j :=
      Filter.eventually_all.mpr (fun j => hnear j (hfar j))
    have ht := actual_exterior_tail_sum_transport p κ hp hq path (fun t => z (path t))
      RU RV X 0 hCr hCt.le (show 0≤1/p by positivity)
      (fun j => (hru j).differentiableAt) (fun j => (hrv j).differentiableAt)
      (fun j => (htailbound j (hfar j)).1.differentiableAt)
      (fun j => (htailbound j (hfar j)).2.1.differentiableAt)
      (fun j => by simpa only [div_eq_mul_inv,one_mul] using hrb j)
      (fun j => by simpa only [div_eq_mul_inv,one_mul] using (htailbound j (hfar j)).2.2)
    have heU : (fun t : ℝ => ∑j,matchedProjectionU hΩ hb hgraph p κ hp hq
        (path t) (z (path t)) (RU t) j (X t)) =ᶠ[𝓝 0]
        (fun t => actualLeadingGreenU hΩ hb hgraph p κ (path t) (z (path t)) (X t)+
          ∑j,(tu j t-RU t j (X t))) := by
      filter_upwards [hnear'] with t hnearT
      rw [(actualLeadingGreen_eq_mass hΩ hb hgraph p κ hp hq (path t) (z (path t)) (X t)).1]
      exact (actual_projected_sum_outer_identity hΩ hb hgraph p κ hp hq
        (path t) (z (path t)) (RU t) (RV t) (X t) hnearT).1
    have heV : (fun t : ℝ => ∑j,matchedProjectionV hΩ hb hgraph p κ hp hq
        (path t) (z (path t)) (RV t) j (X t)) =ᶠ[𝓝 0]
        (fun t => actualLeadingGreenV hΩ hb hgraph p κ (path t) (z (path t)) (X t)+
          ∑j,(tv j t-RV t j (X t))) := by
      filter_upwards [hnear'] with t hnearT
      rw [(actualLeadingGreen_eq_mass hΩ hb hgraph p κ hp hq (path t) (z (path t)) (X t)).2]
      exact (actual_projected_sum_outer_identity hΩ hb hgraph p κ hp hq
        (path t) (z (path t)) (RU t) (RV t) (X t) hnearT).2
    have hu := (hgu'.add ht.1).congr_of_eventuallyEq heU
    have hv' := (hgv'.add ht.2.1).congr_of_eventuallyEq heV
    refine ⟨hu.differentiableAt.hasDerivAt,hv'.differentiableAt.hasDerivAt,?_⟩
    rw [hu.deriv,hv'.deriv]
    let GU := fun t : ℝ => actualLeadingGreenU hΩ hb hgraph p κ (path t) (z (path t)) (X t)
    let GV := fun t : ℝ => actualLeadingGreenV hΩ hb hgraph p κ (path t) (z (path t)) (X t)
    let TU := fun t : ℝ => ∑j,(tu j t-RU t j (X t))
    let TV := fun t : ℝ => ∑j,(tv j t-RV t j (X t))
    have htri := add_le_add (abs_add_le (deriv GU 0) (deriv TU 0))
      (abs_add_le (deriv GV 0) (deriv TV 0))
    have htbnd := ht.2.2.2
    have hfirst : |deriv GU 0+deriv TU 0|+|deriv GV 0+deriv TV 0| ≤ Cg/p+n*(Ct+Cr)/p := by
      have hh : |deriv (fun t => ∑j,(tu j t-RU t j (X t))) 0|+
          |deriv (fun t => ∑j,(tv j t-RV t j (X t))) 0|≤n*(Ct+Cr)/p := by
        simpa only [div_eq_mul_inv,one_mul] using htbnd
      linarith [htri,hg1,hh]
    apply hfirst.trans
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by linarith)
    dsimp [C]
    nlinarith [mul_nonneg (show 0≤Cc+Cg+n*Ct by positivity) hCr]

end PlanarArxiv.Construction
