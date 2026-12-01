import PaperGeometricComplete
import PaperResidualGlobalResidual
import PaperResidualGlobalPotential
import PaperResidualActualPotentialIntegral
import PaperResidualExteriorUniformRemainder
import ResidualLInfinity

/-! Original R56 proof ported to actual C2 Perron construction data.
The inherited R56 authorship and source license are retained. Analytic geometry
upgrades are explicit, and no C4 boundary premise is retained. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open scoped NNReal
open Set Metric MeasureTheory
open scoped BigOperators ENNReal
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Residual
open PlanarPDE.NormalizedBoundary PlanarArxiv.BoundaryGeometry.HolderGeometry
open Matching Geometric ProjectionCell MatchingGreen ProjectionWeak
open ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Full original Lemma 4.1 on the actual constructed matching branch and
the same genuine classical projections. The two star suprema are bounded
separately; the actual exterior remainder has literal L-infinity small-o
with all thresholds chosen before p and all configuration parameters. -/
theorem actual_full_residual_and_potential_bounds {n : ℕ} {Ω : Set Plane}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {α : ℝ≥0} (hholder : ∀x∈frontier Ω,C2alphaGraphBoundaryAt α Ω x)
    (hα : 0<α) (hα1 : α<1)
    {k₀ k₁ m l u ρ σ η : ℝ}
    (hJ : ExpansionParameterInterval k₀ k₁ m l u) (hk₀ : 0<k₀)
    (hk : k₀≤k₁) (hm : 2 < m) {K : Set (Fin n→Plane)} (hK : IsCompact K)
    (hsub : K⊆admissibleConfigurations n Ω) (hρ : 0<ρ)
    (hσ : 0<σ) (_hσ1 : σ<1) (hη : 0<η) (hη1 : η<1) (hηm : η < m - 2 - σ)
    (hinside : ∀ξ∈K, ∀i, ball (ξ i) (4*ρ)⊆Ω)
    (hsep : ∀ξ∈K, ∀i j, i≠j → Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ))) :
    ∃ (U : Set (Fin n→Plane)) (P C : ℝ)
      (T : {M : ℝ // 0≤M} → ℝ) (Q : {τ : ℝ // 0<τ} → ℝ),
      IsOpen U ∧ K⊆U ∧ 0<P ∧ 0<C ∧ (∀ M,0<T M) ∧ (∀ τ,0<Q τ) ∧
      ∀ p κ : ℝ, P≤p → κ∈Icc k₀ k₁ → 2<p ∧ 2<κ*p ∧
      ∀ hp : 1<p, ∀ hq : 1<κ*p,
      ∃ z : (Fin n→Plane)→(Fin n→ℝ×ℝ), ContDiffOn ℝ 1 z U ∧
        (∀ ξ∈U, matchingSystem p κ (canonicalRobin hΩ hΩb hgraph)
          (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ (z ξ)=0 ∧
          ‖z ξ-leadingConfiguration κ (canonicalRobin hΩ hΩb hgraph)
            (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ‖<1) ∧
        ∀ ξ∈K, ∃ RU RV : Fin n→Plane→ℝ,
          (∀i, IsH01Poisson Ω (fun x=>(max (matchedCellV p κ hp hq ξ (z ξ) i x) 0)^p)
            (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) ∧
            IsH01Poisson Ω (fun x=>(max (matchedCellU p κ hp hq ξ (z ξ) i x) 0)^(κ*p))
            (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) ∧
            ContDiffOn ℝ 2 (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) (closure Ω) ∧
            ContDiffOn ℝ 2 (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) (closure Ω) ∧
            EqOn (matchedProjectionU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i) (fun _=>0) (frontier Ω) ∧
            EqOn (matchedProjectionV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i) (fun _=>0) (frontier Ω)) ∧
          let ε := Real.exp (-(p*concentrationRate κ))
          let δ := fun j => Real.exp (-(p*concentrationRate κ+(z ξ j).1))
          let w := residualWeight σ δ ξ
          let f := projectedResidualU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU RV
          let g := projectedResidualV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU RV
          let Rp := projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ (z ξ) RU RV
          BddAbove ((fun x => |f x|/w x) '' Ω) ∧
          BddAbove ((fun x => |g x|/w x) '' Ω) ∧
          starGauge Ω w f+starGauge Ω w g ≤ C*ε^η/p ∧
          (∀ x∈Ω, projectedPotentialU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV x+
            projectedPotentialV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU x ≤
              C*(∑ i,potentialBubbleTail m (δ i) (ξ i) x)+Rp x) ∧
          (∀ i, IntegrableOn (localPotentialDiscrepancy hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU RV i)
              (ball (ξ i) (3*ρ)) ∧
            (∫ x in ball (ξ i) (3*ρ),localPotentialDiscrepancy hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU RV i x) ≤ C*ε^η) ∧
          Measurable Rp ∧ HasCompactSupport Rp ∧
          (∀ i,Disjoint (tsupport Rp) (closedBall (ξ i) (ρ/2))) ∧
          (∀ x,0≤Rp x) ∧ eLpNorm Rp ∞ volume < ∞ ∧
          (∀ M : {M : ℝ // 0≤M}, T M≤p →
            (∀ x,Rp x≤ε^M.1*Real.exp (-p)) ∧
            (eLpNorm Rp ∞ volume).toReal≤ε^M.1*Real.exp (-p)) ∧
          (∀ M : {M : ℝ // 0≤M}, ∀ τ : {τ : ℝ // 0<τ}, max (T M) (Q τ)≤p →
            (eLpNorm Rp ∞ volume).toReal/ε^M.1≤τ.1) := by
  classical
  obtain ⟨U,P₀,C₀,hU,hKU,hP₀,hC₀,hGeo⟩ := actual_full_local_geometric_errors
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hK hsub hρ hinside hsep
  obtain ⟨L,hL,hlead⟩ := canonical_leading_configuration_bound (k₁:=k₁) hΩ hΩb hgraph hk₀ hK hsub
  have hE : 0≤L+1 := by linarith
  obtain ⟨P₁,C₁,_hP₁,hC₁,hRes⟩ := uniform_actual_residual_bound
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hσ.le hη hη1 hηm.le hρ hE hC₀.le hC₀.le hK hinside hsep
  obtain ⟨P₂,C₂,_hP₂,hC₂,hPot⟩ := uniform_actual_global_potential (n:=n)
    hΩ hΩb hgraph hJ hk₀ hk hm hρ hE hC₀.le hC₀.le
  obtain ⟨P₃,C₃,_hP₃,hC₃,hInt⟩ := uniform_actual_potential_integral (n:=n)
    hΩ hΩb hgraph hJ hk₀ hk hm hη hη1 (show η < m - 2 by linarith)
    (show 0≤3*ρ by positivity) hE hC₀.le hC₀.le
  have hTail (M : {M : ℝ // 0≤M}) := uniform_actual_exterior_remainder
    hΩ hΩb hgraph hholder hα hα1 hJ hk₀ hk hm hρ hE M.2 hK hinside
  choose T hTpos hT using hTail
  have hSmall (τ : {τ : ℝ // 0<τ}) := uniform_linfty_smallness τ.1 τ.2
  choose Q hQpos hQ using hSmall
  let zeroM : {M : ℝ // 0≤M} := ⟨0,le_rfl⟩
  let C := max C₁ (max C₂ C₃)
  have hC : 0<C := hC₁.trans_le (le_max_left _ _)
  refine ⟨U,max P₀ (max P₁ (max P₂ (max P₃ (T zeroM)))),C,T,Q,hU,hKU,
    hP₀.trans_le (le_max_left _ _),hC,hTpos,hQpos,?_⟩
  intro p κ hpP hκ
  have hp₀ : P₀≤p := (le_max_left _ _).trans hpP
  have hp₁ : P₁≤p := (le_max_left _ _).trans ((le_max_right _ _).trans hpP)
  have hp₂ : P₂≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP))
  have hp₃ : P₃≤p := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  have hpT : T zeroM≤p := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hpP)))
  obtain ⟨hp2,hq2,hgeo⟩ := hGeo p κ hp₀ hκ
  refine ⟨hp2,hq2,?_⟩
  intro hp hq
  obtain ⟨z,hzC,hz,hloc⟩ := hgeo hp hq
  refine ⟨z,hzC,hz,?_⟩
  intro ξ hξ
  obtain ⟨RU,RV,hspec,hg⟩ := hloc ξ hξ
  have hzbound : ‖z ξ‖≤L+1 := (norm_le_norm_sub_add (z ξ)
    (leadingConfiguration κ (canonicalRobin hΩ hΩb hgraph)
      (fun x y=>canonicalGreen hΩ hΩb hgraph (x,y)) ξ)).trans
    (by linarith [(hz ξ (hKU hξ)).2,hlead κ hκ ξ hξ])
  have hzi : ∀i, |(z ξ i).1|≤L+1 ∧ |(z ξ i).2|≤L+1 := by
    intro i
    have hn := (norm_le_pi_norm (z ξ) i).trans hzbound
    exact ⟨by simpa only [Real.norm_eq_abs] using (norm_fst_le (z ξ i)).trans hn,
      by simpa only [Real.norm_eq_abs] using (norm_snd_le (z ξ i)).trans hn⟩
  have hmatch := (hz ξ (hKU hξ)).1
  have hGeom : ∀ i : Fin n, ∀ x ∈ ball (ξ i) (3*ρ),
      (|actualErrorU hΩ hΩb hgraph p κ ξ (z ξ) i x|+
        |actualErrorV hΩ hΩb hgraph p κ ξ (z ξ) i x| ≤ C₀*‖x-ξ i‖) ∧
      (|localRemainderU hΩ hΩb hgraph p κ hp hq ξ (z ξ) RU i x|+
        |localRemainderV hΩ hΩb hgraph p κ hp hq ξ (z ξ) RV i x| ≤
          C₀*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) :=
    fun i x hx => ⟨((hg i).2.2 x hx).2.2.1,((hg i).2.2 x hx).2.2.2.2.2.2⟩
  have hr := (hRes p κ hp₁ hκ).2.2 hp hq ξ hξ (z ξ) hzi RU RV hspec hmatch hGeom
  have he := fun i x hx => (hGeom i x hx).1
  have hmrem := fun i x hx => (hGeom i x hx).2
  have hpot := (hPot p κ hp₂ hκ).2.2 hp hq ξ (z ξ) hzi RU RV hspec hmatch he hmrem
  have hint := fun i => (hInt p κ hp₃ hκ).2.2 hp hq ξ (z ξ) hzi RU RV hspec hmatch i
    ((ball_subset_ball (by linarith : 3*ρ≤4*ρ)).trans (hinside ξ hξ i)) (he i) (hmrem i)
  have hR := (hT zeroM p κ hpT hκ).2.2 hp hq ξ hξ (z ξ) RU RV hzi hspec
  let ε := Real.exp (-(p*concentrationRate κ))
  let Rp := projectedExteriorRemainder hΩ hΩb hgraph p κ ρ hp hq ξ (z ξ) RU RV
  have hε : 0<ε := Real.exp_pos _
  have hRp (x : Plane) : 0≤Rp x ∧ Rp x≤Real.exp (-p) := by
    refine ⟨(hR.2.2.2 x).1,?_⟩
    simpa only [zeroM,Real.rpow_zero,one_mul] using (hR.2.2.2 x).2.1
  have hFinite := (linfty_bounds Rp (Real.exp (-p)) (Real.exp_pos _).le hRp).2.1
  refine ⟨RU,RV,hspec,?_⟩
  dsimp only
  refine ⟨hr.1,hr.2.1,?_,?_,?_,hR.1,hR.2.1,hR.2.2.1,fun x=>(hRp x).1,hFinite,?_,?_⟩
  · exact hr.2.2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε.le η)) (by linarith))
  · intro x hx
    have hs : 0≤∑i,potentialBubbleTail m (Real.exp (-(p*concentrationRate κ+(z ξ i).1))) (ξ i) x :=
      Finset.sum_nonneg (fun _ _ => by dsimp [potentialBubbleTail]; positivity)
    exact (hpot x hx).trans (add_le_add
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hs) le_rfl)
  · intro i
    refine ⟨(hint i).1,?_⟩
    exact (hint i).2.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (Real.rpow_nonneg hε.le η))
  · intro M hpM
    have hb := (hT M p κ hpM hκ).2.2 hp hq ξ hξ (z ξ) RU RV hzi hspec
    have hpoint : ∀ x, 0≤Rp x ∧ Rp x≤ε^M.1*Real.exp (-p) := fun x => ⟨(hb.2.2.2 x).1,(hb.2.2.2 x).2.1⟩
    exact ⟨fun x=>(hpoint x).2,(linfty_bounds Rp (ε^M.1*Real.exp (-p)) (by positivity) hpoint).2.2⟩
  · intro M τ hpMQ
    have hb := (hT M p κ ((le_max_left _ _).trans hpMQ) hκ).2.2 hp hq ξ hξ (z ξ) RU RV hzi hspec
    exact (hQ τ p ((le_max_right _ _).trans hpMQ) ε hε M.1 Rp
      (fun x=>⟨(hb.2.2.2 x).1,(hb.2.2.2 x).2.1⟩)).2

end PlanarArxiv.Construction
