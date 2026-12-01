import PaperTubeModulationActualBackgroundLipschitz
import PaperTubeModulationBackgroundScaledTesting
import PaperTubeModulationBackgroundClosedMoments
import PaperTubeModulationActualScaledScale
import TubeModulationScaledMomentEntries
import TubeModulationIntegralBounds
import TubeModulationGramEquiv
import TubeModulationAnalyticEndgame

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open scoped NNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.TubeModulation
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint
  ProjectionCell TransportCorrection ConstructedNondegenerate
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The actual approximate family supplies every analytic hypothesis of
the modulation contraction, with all constants fixed before p and kappa.
No derivative estimate, matrix invertibility or zero is a premise. -/
theorem actual_background_family_scaled_zero {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1)
    {k₀ k₁ ρ H Cg Cr m l u σ η Cd:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0 < k₀) (hk:k₀ ≤ k₁) (hm : 2  <  m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg) (hCr:0 ≤ Cr)
    {K K₀:Set (Fin N → E)} (hK:IsCompact K) (hConv:Convex ℝ K)
    (hsub:K⊆admissibleConfigurations N Ω) (hK₀:IsCompact K₀) (hK₀sub:K₀⊆interior K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    {χ ζ:ℝ → ℝ} (hχ:ContDiff ℝ 1 χ) (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hχ01:∀s,χ s∈Icc (0:ℝ) 1) (hχcut:∀s,2*ρ ≤ s → χ s=0)
    (hζ:Continuous ζ) (hζabs:∀s≥0,|ζ s| ≤ 1)
    (hone:∀s,0 ≤ s → s ≤ 13*ρ/4 → ζ s=1) (hcut:∀s,7*ρ/2 ≤ s → ζ s=0) (hCd:0 ≤ Cd) :
    ∃P M r₀ Cw:ℝ,0 < P ∧0 < M ∧0 < r₀ ∧0 < Cw ∧∀p κ:ℝ,P ≤ p → κ∈Icc k₀ k₁ → 
      ∀d:K → ActualLinearBackground hΩ hb hg k₀ k₁ ρ H Cg Cr m K,
      (∀ξ,(d ξ).p=p) → (∀ξ,(d ξ).κ=κ) → (∀ξ,(d ξ).ξ=ξ) → 
      ∀F:BackgroundFamilySupply d χ ζ σ η Cd,∀ξ₀:K,(ξ₀:Fin N → E)∈K₀ → 
      let δ₀:=fun i=>Real.exp (-(p*concentrationRate κ+((d ξ₀).z i).1))
      (∀t:Fin N×Fin 2 → ℝ,‖t‖ ≤ M*r₀/p → physicalCenterMap p δ₀ ξ₀ t∈interior K) ∧
      ∀z:(closure Ω →ᵇ ℝ)×(closure Ω →ᵇ ℝ),‖z-F.B ξ₀‖ ≤ r₀/p → 
      ∃t:Fin N×Fin 2 → ℝ,‖t‖ ≤ M*‖z-F.B ξ₀‖ ∧
        modulationMomentMap (closedIntegralCLM hΩ hb) z (F.Q ∘ physicalCenterMap p δ₀ ξ₀)
          (F.B ∘ physicalCenterMap p δ₀ ξ₀) t=0 ∧
        ‖z-F.B (physicalCenterMap p δ₀ ξ₀ t)‖ ≤ (1+Cw*M)*‖z-F.B ξ₀‖ ∧
        ∀s:Fin N×Fin 2 → ℝ,‖s‖ ≤ M*r₀/p → 
          modulationMomentMap (closedIntegralCLM hΩ hb) z (F.Q ∘ physicalCenterMap p δ₀ ξ₀)
            (F.B ∘ physicalCenterMap p δ₀ ξ₀) s=0 → s=t := by
  classical
  have hχb:∀s,|χ s| ≤ 1:=fun s=>by rw [abs_of_nonneg (hχ01 s).1]; exact (hχ01 s).2
  obtain ⟨PQ,CQ,hPQ,hCQ,hQbound⟩:=background_family_scaled_testing_L1
    (hΩ:=hΩ) (hb:=hb) (hg:=hg) (Cg:=Cg) (Cr:=Cr) (H:=H) hJ hk₀ hk hK hsub hχ hnear hχb hχcut
  obtain ⟨PW,Cw,hPW,hCw,hWbound⟩:=actual_background_family_scaled_lipschitz
    hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hCr hK hinside hsep hζabs hCd
  obtain ⟨B,G,hB,hG,hGram⟩:=canonical_gram_uniform_equiv (ι:=Fin N×Fin 2) (k₁:=k₁) hk₀
  obtain ⟨M,r₀,ε,hM,hr₀,hε,hEnd⟩:=uniform_modulation_analytic_endgame
    (S:=closure Ω) (ι:=Fin N×Fin 2) hB.le testingMass_nonneg hCQ.le hCw.le
  let R:=Real.exp (2*H)
  have hR:0 < R:=Real.exp_pos _
  let e:=ε/(2*(R+1))
  let q:=ε/(2*(G+1))
  have he:0 < e:=by dsimp only [e]; positivity
  have hq:0 < q:=by dsimp only [q]; positivity
  have herr:R*e+q*G ≤ ε:=by
    have h₁:R*e ≤ ε/2:=by
      dsimp only [e]
      rw [←mul_div_assoc]
      apply (div_le_iff₀ (by positivity : 0 < 2*(R+1))).mpr
      nlinarith
    have h₂:q*G ≤ ε/2:=by
      dsimp only [q]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (by positivity : 0 < 2*(G+1))).mpr
      nlinarith
    linarith
  obtain ⟨PM,_hPM,hMoment⟩:=background_family_uniform_closed_moments
    (N:=N) (hΩ:=hΩ) (hb:=hb) (hg:=hg) (K:=K) (σ:=σ) (η:=η)
    hk₀ hk hH hρ hCg hCr hm hχ hnear hχ01 hχcut hζ hone hcut hCd he
  obtain ⟨PS,_D,hPS,_hD,hScale⟩:=actual_background_scaled_scale_control
    hΩ hb hg hJ hk₀ hk hK hsub hConv hK₀ hK₀sub (R:=M*r₀) (by positivity) hq
  let P:=max PQ (max PW (max PM PS))
  have hP:0 < P:=(zero_lt_one.trans hPQ).trans_le (le_max_left _ _)
  refine ⟨P,M,r₀,Cw,hP,hM,hr₀,hCw,?_⟩
  intro p κ hp hκ d hdp hdk hdx F ξ₀ hξ₀ δ₀
  have hp0:0 < p:=hP.trans_le hp
  have hpQ:PQ ≤ p:=(le_max_left _ _).trans hp
  have hpW:PW ≤ p:=(le_max_left _ _).trans ((le_max_right _ _).trans hp)
  have hpM:PM ≤ p:=(le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  have hpS:PS ≤ p:=(le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hp))
  obtain ⟨_hδbase,hscale⟩:=hScale p κ hpS hκ d hdp hdk F ξ₀ hξ₀
  have hmap:∀t:Fin N×Fin 2 → ℝ,‖t‖ ≤ M*r₀/p → physicalCenterMap p δ₀ ξ₀ t∈interior K:=
    fun t ht=>(hscale t ht).1
  refine ⟨hmap,?_⟩
  let S:=closedBall (0:Fin N×Fin 2 → ℝ) (M*r₀/p)
  have hS:Convex ℝ S:=convex_closedBall _ _
  have hS0:(0:Fin N×Fin 2 → ℝ)∈S:=mem_closedBall_self (by positivity)
  have hSM:∀t∈S,physicalCenterMap p δ₀ ξ₀ t∈interior K:=
    fun t ht=>hmap t (by simpa only [S,mem_closedBall,dist_zero_right] using ht)
  obtain ⟨_hWs,_hWD,hWL⟩:=hWbound p κ hpW d hdp hdk F ξ₀ S hS hSM
  let W:=F.B ∘ physicalCenterMap p δ₀ ξ₀
  let Q:=F.Q ∘ physicalCenterMap p δ₀ ξ₀
  let I:=closedIntegralCLM hΩ hb
  have hQdiff (t) (ht:‖t‖ ≤ M*r₀/p):DifferentiableAt ℝ F.Q (physicalCenterMap p δ₀ ξ₀ t):=
    ((F.hQ _ (hmap t ht)).contDiffAt (isOpen_interior.mem_nhds (hmap t ht))).differentiableAt (by norm_num)
  have hBdiff (t) (ht:‖t‖ ≤ M*r₀/p):DifferentiableAt ℝ F.B (physicalCenterMap p δ₀ ξ₀ t):=
    ((F.hB _ (hmap t ht)).contDiffAt (isOpen_interior.mem_nhds (hmap t ht))).differentiableAt (by norm_num)
  have hdiff:∀t,‖t‖ ≤ M*r₀/p → DifferentiableAt ℝ Q t ∧DifferentiableAt ℝ W t:=by
    intro t ht
    exact ⟨(hQdiff t ht).comp t (physicalCenterMap_hasFDerivAt p δ₀ ξ₀ t).differentiableAt,
      (hBdiff t ht).comp t (physicalCenterMap_hasFDerivAt p δ₀ ξ₀ t).differentiableAt⟩
  have hbase:∀μ,∀b:closure Ω →ᵇ ℝ,|I (Q 0 μ*b)| ≤ testingMass*‖b‖:=by
    intro μ b
    apply actual_testing_weighted_integral_bound hΩ hb hχ.continuous hχb
      (δ:=δ₀ μ.1) (Real.exp_pos _) ((ξ₀:Fin N → E) μ.1) μ.2
    intro x
    change F.Q (physicalCenterMap p δ₀ ξ₀ 0) μ x=_
    rw [physicalCenterMap_zero,F.hQbase]
    simp only [ActualLinearBackground.testingWeight,hdp,hdk,hdx,δ₀]
  have hDQ:∀t,‖t‖ ≤ M*r₀/p → ∀μ ν,∀b:closure Ω →ᵇ ℝ,
      |I (fderiv ℝ Q t (Pi.single ν 1) μ*b)| ≤ CQ*p*‖b‖:=by
    intro t ht μ ν b
    dsimp only [Q]
    rw [physicalCenterMap_comp_fderiv_single p δ₀ ξ₀ F.Q t (hQdiff t ht) ν]
    apply closed_integral_mul_bound_of_L1 hΩ hb
    let β:K:=⟨physicalCenterMap p δ₀ ξ₀ t,interior_subset (hmap t ht)⟩
    exact hQbound p κ hpQ hκ d hdp hdk ζ σ η Cd F (interior K) hConv.interior Subset.rfl
      ξ₀ β (hK₀sub hξ₀) (hmap t ht) ν.1 ν.2 μ
  obtain ⟨hgG,L,hLdef,hL⟩:=hGram κ hκ
  have hDW:∀t,‖t‖ ≤ M*r₀/p → ∀μ ν,
      |I (Q t μ*((fderiv ℝ W t (Pi.single ν 1)).1+(fderiv ℝ W t (Pi.single ν 1)).2))+
        (if μ=ν then canonicalTranslationGram κ else 0)| ≤ ε:=by
    intro t ht μ ν
    let β:K:=⟨physicalCenterMap p δ₀ ξ₀ t,interior_subset (hmap t ht)⟩
    let δ:=fun i=>Real.exp (-(p*concentrationRate κ+(F.Z β i).1))
    have hraw:∀μ ν:Fin N×Fin 2,
        |p*δ μ.1*I (F.Q β μ*
          ((fderiv ℝ F.B β (configurationCoordinateDirection ν.1 ν.2)).1+
           (fderiv ℝ F.B β (configurationCoordinateDirection ν.1 ν.2)).2))+
          (if μ=ν then canonicalTranslationGram κ else 0)| ≤ e:=by
      intro μ ν
      have hin:∀j,ball ((d β).ξ j) (4*ρ)⊆Ω:=by simpa only [hdx] using hinside β β.property
      have hsp:∀i j,i≠j → Disjoint (ball ((d β).ξ i) (4*ρ)) (ball ((d β).ξ j) (4*ρ)):=by
        simpa only [hdx] using hsep β β.property
      have hh:=hMoment d F β (hmap t ht) (by simpa only [hdp] using hpM) hin hsp ν μ
      have heq:(ν.1=μ.1 ∧ μ.2=ν.2)↔μ=ν:=by
        constructor
        · intro h
          exact Prod.ext h.1.symm h.2
        · intro h
          subst ν
          exact ⟨rfl,rfl⟩
      simpa only [hdp,hdk,heq,δ,F.hZbase] using hh
    have hh:=physical_scaled_background_moment_entries I F.Q F.B δ₀ δ ξ₀ t hp0
      (fun _=>Real.exp_pos _) (fun _=>Real.exp_pos _) he.le hq.le hG.le hgG
      (hscale t ht).2.1 (hscale t ht).2.2 (hBdiff t ht) hraw μ ν
    exact hh.trans herr
  have hvar:∀t,‖t‖ ≤ M*r₀/p → ‖W t-W 0‖ ≤ Cw*‖t‖:=by
    intro t ht
    have htS:t∈S:=by simpa only [S,mem_closedBall,dist_zero_right] using ht
    simpa only [W,Function.comp_def,sub_zero] using hWL 0 hS0 t htS
  intro z hz
  have hz':‖z-W 0‖ ≤ r₀/p:=by simpa only [W,Function.comp_def,physicalCenterMap_zero] using hz
  obtain ⟨t,ht,hzero,hres,_hpos,hunique⟩:=hEnd p hp0 (canonicalTranslationGram κ) L hLdef hL
    I Q W hdiff hbase hDQ hDW hvar z hz'
  refine ⟨t,?_,hzero,?_,hunique⟩
  · simpa only [W,Function.comp_def,physicalCenterMap_zero] using ht
  · simpa only [W,Function.comp_def,physicalCenterMap_zero] using hres

end PlanarArxiv.Construction
