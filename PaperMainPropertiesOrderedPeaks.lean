import MainPropertiesOrderedPeaks
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperMainPropertiesChosenPeaks
import PaperMainPropertiesLocationRates

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter Metric RadialShooting
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.TransportCorrection
open scoped NNReal
namespace PlanarArxiv.Construction
open ReducedEquations NonlinearFixedPoint LinearInverse Residual ProjectedLinear ProjectionCell Matching Geometric
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge IndividualPeaks
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Ordered vectors of the actual two component peaks inherit a uniform
exponential and quadratic-polynomial displacement from the same centers.
Both the native configuration norm and its genuine Euclidean norm are retained. -/
theorem main_properties_ordered_peak_vectors {N:ℕ} {Ω:Set Plane}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α₀ : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α₀ Ω x)
    (hα₀ : 0<α₀) (hα₀1 : α₀<1)
    {k₀ k₁ m l u ρ H Cg σ η C₀ Cforce:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀) (hk:k₀ ≤ k₁)
    (hm:2+σ < m) (hρ:0 < ρ) (hH:0 ≤ H) (hCg:0 ≤ Cg)
    {K:Set (Fin N→Plane)} (hK:IsCompact K)
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hσ:0 < σ) (hσ2:σ ≤ 2) (hη:0 < η) (hη1:η < 1) (hηm:η ≤ m-2-σ)
    {χ:ℝ→ℝ} (hχb:∀s,|χ s| ≤ 1) (hχ:ContDiff ℝ 2 χ)
    (hnear:∀ᶠs in 𝓝 (0:ℝ),χ s=1)
    (hone:∀s,0 ≤ s→s ≤ ρ→χ s=1) (hcut:∀s,3*ρ ≤ s→χ s=0)
    (hC₀:0 < C₀) :
    ∃ρs P Cp Ce c:ℝ,0<ρs ∧ρs≤ρ/2 ∧0<P ∧0<Cp ∧0<Ce ∧0<c ∧∀p≥P,
      ∀A:ActualC1ReducedFamily hΩ hb hgraph k₀ k₁ ρ H Cg m η C₀ Cforce p χ K,
      ∀κ:Icc k₀ k₁,∀ξ:K,
      let U:=fun x=>(A.d (κ,ξ)).sumU x+(A.a (κ,ξ)).φ x
      let V:=fun x=>(A.d (κ,ξ)).sumV x+(A.a (κ,ξ)).ψ x
      ∃xU xV:Fin N→Plane,
        (∀i,PhysicalCorePeak U (ξ.val i) ρs (xU i) ∧PhysicalCorePeak V (ξ.val i) ρs (xV i)) ∧
        (‖xU-ξ.val‖+‖xV-ξ.val‖≤Cp/p^2) ∧
        (‖WithLp.toLp 2 xU-WithLp.toLp 2 ξ.val‖+
          ‖WithLp.toLp 2 xV-WithLp.toLp 2 ξ.val‖≤Cp/p^2) ∧
        (‖xU-ξ.val‖+‖xV-ξ.val‖≤Ce*p*Real.exp (-c*p)) ∧
        (‖WithLp.toLp 2 xU-WithLp.toLp 2 ξ.val‖+
          ‖WithLp.toLp 2 xV-WithLp.toLp 2 ξ.val‖≤Ce*p*Real.exp (-c*p)) := by
  classical
  obtain ⟨ρs,PP,C,Ch,hρs,hρsρ,hPP,hC,_hCh,hPeaks⟩:=main_properties_chosen_peaks (Cforce:=Cforce)
    hΩ hb hgraph hholder hα₀ hα₀1 hJ hk₀ hk hm hρ hH hCg hK hinside hsep
    hσ hσ2 hη hη1 hηm hχb hχ hnear hone hcut hC₀
  obtain ⟨PR,_hPR,hRate⟩:=main_properties_peak_polynomial_rate hk₀ hk hη
  obtain ⟨c,hc,hExp⟩:=main_properties_uniform_exponential_rate hk₀ hk hη
  obtain ⟨Knorm,hKn,hNorm⟩:=configuration_euclidean_norm_bound N
  let F:=C*Real.exp H
  let Cb:=2*Knorm*F
  have hF:0<F:=mul_pos hC (Real.exp_pos H)
  have hKn0:0≤Knorm:=zero_le_one.trans hKn
  have hCb:0<Cb:=by dsimp [Cb];positivity
  refine ⟨ρs,max PP PR,Cb,Cb,c,hρs,hρsρ,hPP.trans_le (le_max_left _ _),hCb,hCb,hc,?_⟩
  intro p hp A κ ξ U V
  have hpP:PP≤p:=(le_max_left _ _).trans hp
  have hpR:PR≤p:=(le_max_right _ _).trans hp
  have hp0:0<p:=hPP.trans_le hpP
  let ε:=Real.exp (-(p*concentrationRate κ))
  have hε:0≤ε^η:=Real.rpow_nonneg (Real.exp_pos _).le _
  have hlam:0<concentrationRate κ:=(concentrationRate_compact_bounds hk₀ κ.property).1.trans_le
    (concentrationRate_compact_bounds hk₀ κ.property).2.1
  have hpeak:=hPeaks p hpP A κ ξ
  dsimp only [ActualIndividualPeakBounds] at hpeak
  choose xU xV hPU hPV _hdu _hdv hd _hh using hpeak
  have hδ (i:Fin N):Real.exp (-(p*concentrationRate κ+((A.d (κ,ξ)).z i).1))≤Real.exp H:=by
    apply Real.exp_le_exp.mpr
    have hz:=neg_le_of_abs_le ((A.d (κ,ξ)).hz i).1
    nlinarith [mul_nonneg hp0.le hlam.le]
  have hpair (i:Fin N):‖xU i-ξ.val i‖+‖xV i-ξ.val i‖≤F*(p*ε^η):=by
    have hh:‖xU i-ξ.val i‖+‖xV i-ξ.val i‖≤
        C*p*Real.exp (-(p*concentrationRate κ+((A.d (κ,ξ)).z i).1))*ε^η:=by
      simpa only [A.hdp,A.hdk,A.hdx] using hd i
    exact hh.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hδ i) (mul_nonneg hC.le hp0.le)) hε).trans_eq (by dsimp [F];ring))
  have hbound:0≤F*(p*ε^η):=mul_nonneg hF.le (mul_nonneg hp0.le hε)
  have hnU:‖xU-ξ.val‖≤F*(p*ε^η):=by
    apply (pi_norm_le_iff_of_nonneg hbound).2
    intro i
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hpair i)
  have hnV:‖xV-ξ.val‖≤F*(p*ε^η):=by
    apply (pi_norm_le_iff_of_nonneg hbound).2
    intro i
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (hpair i)
  have hns:‖xU-ξ.val‖+‖xV-ξ.val‖≤2*F*(p*ε^η):=by linarith
  have hNative:‖xU-ξ.val‖+‖xV-ξ.val‖≤Cb*(p*ε^η):=hns.trans (by
    dsimp [Cb]
    nlinarith [mul_nonneg (sub_nonneg.mpr hKn) hbound])
  have hEuclidean:‖WithLp.toLp 2 xU-WithLp.toLp 2 ξ.val‖+
      ‖WithLp.toLp 2 xV-WithLp.toLp 2 ξ.val‖≤Cb*(p*ε^η):=by
    have hh:=add_le_add (hNorm xU ξ.val) (hNorm xV ξ.val)
    have hm:=mul_le_mul_of_nonneg_left hns hKn0
    dsimp [Cb]
    nlinarith
  have hpoly:Cb*(p*ε^η)≤Cb/p^2:=(mul_le_mul_of_nonneg_left (hRate p κ hpR κ.property) hCb.le).trans_eq (by ring)
  have hexp:Cb*(p*ε^η)≤Cb*p*Real.exp (-c*p):=by
    have hh:=mul_le_mul_of_nonneg_left (hExp p κ hp0.le κ.property) (mul_nonneg hCb.le hp0.le)
    simpa only [mul_assoc] using hh
  refine ⟨xU,xV,?_,hNative.trans hpoly,hEuclidean.trans hpoly,hNative.trans hexp,hEuclidean.trans hexp⟩
  intro i
  constructor
  · simpa only [A.hdx] using hPU i
  · simpa only [A.hdx] using hPV i

end PlanarArxiv.Construction
