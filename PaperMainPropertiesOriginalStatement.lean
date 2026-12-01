import MainPropertiesOriginalStatement
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperMainPropertiesStatement
import PaperMainPropertiesOrderedPeaks

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
noncomputable section
open Set Filter Metric
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open Matching MatchingGreen Geometric ProjectedLinear LinearInverse NonlinearFixedPoint ProjectionCell
  ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge ReducedC1 ReducedEquations Nondegenerate
  TubeModulation TubeUniqueness IndividualPeaks
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- All original properties are simultaneous on one actual family, with
constants chosen before p and kappa and the original sum-norm neighborhood. -/
theorem original_main_properties_with_parameters {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (hconn:IsPreconnected Ω)
    {k₀ k₁ m l u σ η:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm:2+σ < m) (hσ:0<σ) (hσ2:σ≤2)
    (hη:0<η) (hη1:η<1) (hηm:η ≤ m-2-σ)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P₀ Ccorr Cforce:ℝ,
      0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P₀ ∧ 0<Ccorr ∧ 0<Cforce ∧
      IsCompact (closedBall ξstar R) ∧ closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      Convex ℝ (closedBall ξstar R) ∧ ContDiff ℝ ∞ χ ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧
      (∀s,2*ρ ≤ s → χ s=0) ∧ (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      ∃A:(p:ℝ)→P₀≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ
        (closedBall ξstar R),
      ∃Ξ:(p:ℝ)→P₀≤p→Icc k₀ k₁→closedBall ξstar R,
        (∀p hp,Continuous (Ξ p hp)) ∧
        (∀p hp κ j,((A p hp).a (κ,Ξ p hp κ)).c j=0) ∧
        (∀ε>0,∃Q:ℝ,P₀≤Q ∧ ∀p hp,Q≤p → ∀κ,‖(Ξ p hp κ:Fin N→E)-ξstar‖<ε) ∧
        ∃P ρs cI Cloc Csingle c:ℝ,P₀≤P ∧ 0<P ∧ 0<ρs ∧ ρs≤ρ/2 ∧
          0<cI ∧ 0<Cloc ∧ 0<Csingle ∧ 0<c ∧
          ∀p(hp₀:P₀≤p),P≤p→∀κ:Icc k₀ k₁,
            ActualMainProperties (A p hp₀) κ (Ξ p hp₀ κ) ξstar L ρs cI Cloc Csingle c := by
  classical
  obtain ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,Cr,B,b,D,Ds,hR,hρ,hH,hCg,hP₀,hCc,hCf,hCr,hB,hbpos,hD,hDs,hK,hConv,hsub,
    hχinf,hχb,hχone,hχcut,hχ01,hnear,hinside,hsep,A,Bf,_hAB,_hopen,_hballconv,_hstar,hA⟩:=
    main_properties_joint_chosen_family hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit
  choose Ξ Us Vs hΞ _hΞv _hUV _hUVc hChosen _hContinuity using hA
  have hcz : ∀p hp κ j,((A p hp).a (κ,Ξ p hp κ)).c j=0 :=
    fun p hp κ => (hChosen p hp κ).2.2.2.2.2.1
  have hconv : ∀ε>0,∃Q:ℝ,P₀≤Q ∧ ∀p hp,Q≤p → ∀κ,‖(Ξ p hp κ:Fin N→E)-ξstar‖<ε := by
    have hlim : Tendsto (fun p:ℝ=>D*Real.log p/p) atTop (𝓝 0) := by
      have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul D
      simpa only [pow_one,one_mul,add_zero,mul_zero,mul_div_assoc] using hh
    intro ε hε
    obtain ⟨Q,hQ⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
    refine ⟨max P₀ Q,le_max_left _ _,?_⟩
    intro p hp hpQ κ
    exact ((hChosen p hp κ).2.2.2.2.2.2.1).trans_lt
      (hQ p ((le_max_right _ _).trans hpQ))
  have hχ:ContDiff ℝ 2 χ:=hχinf.of_le
    (WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top))
  obtain ⟨PN,hPN,hNondeg⟩:=main_properties_chosen_nondegenerate (C:=Cforce)
    hΩ hb hg hholder hα₀ hα₀1 hconn hJ hk₀ hk hm hρ hH hCg.le hCc hK hsub hinside hsep
    hσ hσ2 hη hη1 hηm hχ01 hχ hnear hχone hχcut
  let O₀:=ball ξstar (R/2)
  have hRhalf:0<R/2:=by positivity
  have hO₀:O₀∈𝓝 ξstar:=ball_mem_nhds _ hRhalf
  have hK₀:IsCompact (closure O₀):=by
    rw [show closure O₀=closedBall ξstar (R/2) from closure_ball _ hRhalf.ne']
    exact isCompact_closedBall _ _
  have hK₀sub:closure O₀⊆interior (closedBall ξstar R):=by
    rw [show closure O₀=closedBall ξstar (R/2) from closure_ball _ hRhalf.ne',
      interior_closedBall ξstar hR.ne']
    exact closedBall_subset_ball (by linarith)
  obtain ⟨PU,cstar,hPU,hcstar,hUnique⟩:=main_properties_chosen_polynomial (Cforce:=Cforce)
    hΩ hb hg hholder hα₀ hα₀1 hconn hJ hk₀ hk hm hρ hH hCg.le hCc hD.le hK hConv hsub hinside hsep
    hσ hσ2 hη hη1 hηm hχinf hnear hχ01 hχcut ξstar O₀ hO₀ hK₀ hK₀sub
  obtain ⟨PL,Cf,Cs,cs,hPL,hCfLoc,hCs,hcs,hLoc⟩:=main_properties_same_zero_location
    (ρ:=ρ) (H:=H) (Cg:=Cg) (Ccorr:=Ccorr) (B:=B) (b:=b) (χ:=χ)
    hΩ hb hg hholder hα₀ hα₀1 hK hConv hsub (mem_closedBall_self hR.le) L hHess hcrit hk₀ hk hCr hDs hη
      (by linarith : η ≤ m-2)
  obtain ⟨ρs,PP,Cp,Ce,cp,hρs,hρsρ,hPP,hCp,hCe,hcp,hPeaks⟩:=main_properties_ordered_peak_vectors
    (Cforce:=Cforce) hΩ hb hg hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg.le hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hχone (fun s hs=>hχcut s (by linarith)) hCc
  let P:=P₀+PN+PU+PL+PP
  have hP₀P:P₀≤P:=by dsimp [P];linarith
  refine ⟨R,ρ,χ,H,Cg,P₀,Ccorr,Cforce,hR,hρ,hH,hCg,hP₀,hCc,hCf,hK,hsub,hConv,hχinf,hχ01,hχone,hχcut,hnear,hinside,hsep,A,Ξ,hΞ,hcz,hconv,
    P,ρs,cstar/2,Cf+Cp,Cs+Ce,min cs cp,hP₀P,hP₀.trans_le hP₀P,hρs,hρsρ,
    by positivity,by positivity,by positivity,lt_min hcs hcp,?_⟩
  intro p hp₀ hp κ
  have hpN:PN≤p:=by dsimp [P] at hp;linarith
  have hpU:PU≤p:=by dsimp [P] at hp;linarith
  have hpL:PL≤p:=by dsimp [P] at hp;linarith
  have hpP:PP≤p:=by dsimp [P] at hp;linarith
  have hp0:0<p:=hP₀.trans_le hp₀
  let ξ:=Ξ p hp₀ κ
  obtain ⟨hball,hzero,hunique,⟨M,hM⟩,_hraw,hc,hrate,_hrateE,hzRef,hsharp,_hsharpE⟩:=hChosen p hp₀ κ
  have hξint:(ξ:Fin N→E)∈interior (closedBall ξstar R):=by
    simpa only [interior_closedBall ξstar hR.ne'] using hball
  have hc0:((A p hp₀).a (κ,ξ)).c=0:=funext hc
  have hinj:Function.Injective (fderiv ℝ ((A p hp₀).ambientForce κ) ξ):=by
    rw [←hM];exact M.injective
  have hn:=hNondeg p hpN (A p hp₀) κ ξ hξint hc0 hinj
  have hu:=hUnique p hpU (A p hp₀) κ ξ hc0 hrate (by
    intro y hy hyzero
    have hyball:(y:Fin N→E)∈ball ξstar R:=by simpa only [interior_closedBall ξstar hR.ne'] using hy
    obtain ⟨q,hq,hqunique⟩:=hunique
    have hyq:=hqunique ⟨y,hyball⟩ hyzero
    have hxq:=hqunique ⟨ξ,hball⟩ hzero
    exact Subtype.ext (congrArg (fun z:ball ξstar R=>(z:Fin N→E)) (hyq.trans hxq.symm)))
  have hl:=hLoc p hpL (Bf p hp₀) κ ξ hzRef hsharp
  obtain ⟨xU,xV,hphysical,hpair,hpairE,hexp,_hexpE⟩:=hPeaks p hpP (A p hp₀) κ ξ
  let loc:=ξstar+(4*Real.pi*(1+(κ:ℝ)⁻¹)/p) •
    L.symm (canonicalRefinedInteractionTerm hΩ hb hg ξstar)
  have hcenter:‖(ξ:Fin N→E)-loc‖≤Cf/p^2:=by
    simpa only [loc,sub_add_eq_sub_sub] using hl.1
  have hcenterE:‖WithLp.toLp 2 (ξ:Fin N→E)-WithLp.toLp 2 loc‖≤Cf/p^2:=hl.2.1
  have hbump:Cf/p^2≤(Cf+Cp)/p^2:=div_le_div_of_nonneg_right (by linarith) (sq_nonneg p)
  change ActualMainProperties (A p hp₀) κ ξ ξstar L ρs (cstar/2) (Cf+Cp) (Cs+Ce) (min cs cp)
  refine ⟨hu.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2.2.2.2.2,?_,hcenter.trans hbump,
    hcenterE.trans hbump,xU,xV,hphysical,?_,?_,?_,?_,?_⟩
  · intro z hz hnearz
    apply hu.2.2.2.2 z hz
    convert hnearz using 1
    ring
  · have ht:=norm_sub_le_norm_sub_add_norm_sub xU (ξ:Fin N→E) loc
    have hx:‖xU-(ξ:Fin N→E)‖≤Cp/p^2:=by linarith [norm_nonneg (xV-(ξ:Fin N→E))]
    exact (ht.trans (add_le_add hx hcenter)).trans_eq (by ring)
  · have ht:=norm_sub_le_norm_sub_add_norm_sub xV (ξ:Fin N→E) loc
    have hx:‖xV-(ξ:Fin N→E)‖≤Cp/p^2:=by linarith [norm_nonneg (xU-(ξ:Fin N→E))]
    exact (ht.trans (add_le_add hx hcenter)).trans_eq (by ring)
  · have ht:=norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 xU) (WithLp.toLp 2 (ξ:Fin N→E)) (WithLp.toLp 2 loc)
    have hx:‖WithLp.toLp 2 xU-WithLp.toLp 2 (ξ:Fin N→E)‖≤Cp/p^2:=by
      linarith [norm_nonneg (WithLp.toLp 2 xV-WithLp.toLp 2 (ξ:Fin N→E))]
    exact (ht.trans (add_le_add hx hcenterE)).trans_eq (by ring)
  · have ht:=norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 xV) (WithLp.toLp 2 (ξ:Fin N→E)) (WithLp.toLp 2 loc)
    have hx:‖WithLp.toLp 2 xV-WithLp.toLp 2 (ξ:Fin N→E)‖≤Cp/p^2:=by
      linarith [norm_nonneg (WithLp.toLp 2 xU-WithLp.toLp 2 (ξ:Fin N→E))]
    exact (ht.trans (add_le_add hx hcenterE)).trans_eq (by ring)
  · intro hN
    have hcsExp:Real.exp (-cs*p)≤Real.exp (-min cs cp*p):=by
      apply Real.exp_le_exp.mpr; nlinarith [min_le_left cs cp]
    have hcpExp:Real.exp (-cp*p)≤Real.exp (-min cs cp*p):=by
      apply Real.exp_le_exp.mpr; nlinarith [min_le_right cs cp]
    have hs:‖(ξ:Fin N→E)-ξstar‖≤Cs*p*Real.exp (-min cs cp*p):=
      (hl.2.2 hN).1.trans (mul_le_mul_of_nonneg_left hcsExp (mul_nonneg hCs.le hp0.le))
    have he:‖xU-(ξ:Fin N→E)‖+‖xV-(ξ:Fin N→E)‖≤Ce*p*Real.exp (-min cs cp*p):=
      hexp.trans (mul_le_mul_of_nonneg_left hcpExp (mul_nonneg hCe.le hp0.le))
    refine ⟨hs.trans ?_,?_,?_⟩
    · gcongr;linarith
    · have ht:=norm_sub_le_norm_sub_add_norm_sub xU (ξ:Fin N→E) ξstar
      have hx:‖xU-(ξ:Fin N→E)‖≤Ce*p*Real.exp (-min cs cp*p):=by
        linarith [norm_nonneg (xV-(ξ:Fin N→E))]
      exact (ht.trans (add_le_add hx hs)).trans_eq (by ring)
    · have ht:=norm_sub_le_norm_sub_add_norm_sub xV (ξ:Fin N→E) ξstar
      have hx:‖xV-(ξ:Fin N→E)‖≤Ce*p*Real.exp (-min cs cp*p):=by
        linarith [norm_nonneg (xU-(ξ:Fin N→E))]
      exact (ht.trans (add_le_add hx hs)).trans_eq (by ring)

/-- Original main theorem with all auxiliary construction parameters supplied internally. -/
theorem original_main_properties {N:ℕ} [NeZero N] {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hg:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1) (hconn:IsPreconnected Ω)
    {k₀ k₁:ℝ} (hk₀:0<k₀) (hk:k₀≤k₁)
    {ξstar:Fin N→E} (ha:ξstar∈admissibleConfigurations N Ω)
    (L:(Fin N→E)≃L[ℝ](Fin N→E))
    (hHess:HasFDerivAt (canonicalInteractionGradient hΩ hb hg) L.toContinuousLinearMap ξstar)
    (hcrit:canonicalInteractionGradient hΩ hb hg ξstar=0) :
    ∃m η:ℝ,2 < m ∧ 0<η ∧ η<1 ∧
    ∃R ρ:ℝ,∃χ:ℝ→ℝ,∃H Cg P₀ Ccorr Cforce:ℝ,
      0<R ∧ 0<ρ ∧ 0≤H ∧ 0<Cg ∧ 0<P₀ ∧ 0<Ccorr ∧ 0<Cforce ∧
      IsCompact (closedBall ξstar R) ∧ closedBall ξstar R⊆admissibleConfigurations N Ω ∧
      Convex ℝ (closedBall ξstar R) ∧ ContDiff ℝ ∞ χ ∧
      (∀s,χ s∈Icc (0:ℝ) 1) ∧ (∀s,0 ≤ s → s ≤ ρ → χ s=1) ∧
      (∀s,2*ρ ≤ s → χ s=0) ∧ (∀ᶠs in 𝓝 (0:ℝ),χ s=1) ∧
      (∀ξ∈closedBall ξstar R,∀i,ball (ξ i) (4*ρ)⊆Ω) ∧
      (∀ξ∈closedBall ξstar R,∀i j,i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) ∧
      ∃A:(p:ℝ)→P₀≤p→ActualC1ReducedFamily hΩ hb hg k₀ k₁ ρ H Cg m η Ccorr Cforce p χ
        (closedBall ξstar R),
      ∃Ξ:(p:ℝ)→P₀≤p→Icc k₀ k₁→closedBall ξstar R,
        (∀p hp,Continuous (Ξ p hp)) ∧
        (∀p hp κ j,((A p hp).a (κ,Ξ p hp κ)).c j=0) ∧
        (∀ε>0,∃Q:ℝ,P₀≤Q ∧ ∀p hp,Q≤p → ∀κ,‖(Ξ p hp κ:Fin N→E)-ξstar‖<ε) ∧
        ∃P ρs cI Cloc Csingle c:ℝ,P₀≤P ∧ 0<P ∧ 0<ρs ∧ ρs≤ρ/2 ∧
          0<cI ∧ 0<Cloc ∧ 0<Csingle ∧ 0<c ∧
          ∀p(hp₀:P₀≤p),P≤p→∀κ:Icc k₀ k₁,
            ActualMainProperties (A p hp₀) κ (Ξ p hp₀ κ) ξstar L ρs cI Cloc Csingle c := by
  obtain ⟨m,l,u,σ,η,hJ,hm0,hm,hσ,hσ2,hη,hη1,hηm⟩:=construction_parameter_selection hk₀ hk
  exact ⟨m,η,hm0,hη,hη1,original_main_properties_with_parameters hΩ hb hg hholder hα₀ hα₀1 hconn
    hJ hk₀ hk hm hσ hσ2 hη hη1 hηm ha L hHess hcrit⟩

end PlanarArxiv.Construction
