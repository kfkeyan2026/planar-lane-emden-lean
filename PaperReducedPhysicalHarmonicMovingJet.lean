import ReducedPhysicalHarmonicMovingJet
import PaperConstructionMatching
import PaperNonlinearActualCorrection
import PaperClosedDirichletGraph
import PaperTransportMovingHarmonicParameter
import TransportTailAffineGeometry
import PaperTransportHarmonicMovingEvaluation
import PaperReducedMovingSpatialGradient

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open PlanarPDE.NormalizedBoundary
open PlanarArxiv.BoundaryGeometry.HolderGeometry
open RadialPower RadialPower.ReducedEquations
open scoped NNReal
namespace PlanarArxiv.Construction
local notation "V2" => EuclideanSpace ℝ (Fin 2)
open Transport ProjectionWeak ProjectionSpatial SignedGreen ProjectionBoundaryRegularity.ClassicalBridge

theorem physical_tail_harmonic_moving_first_jet
    {Ω:Set V2} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ∃ C:ℝ,0 < C ∧ ∀ (f:ℝ→ℝ→ℝ) (g:ℝ→ℝ) (A L σ:ℝ→ℝ) (ξ:ℝ→V2)
      (A' L' σ':ℝ) (ξ':V2) (d η:ℝ) (hd:0 < d),
      0 < η → A 0≠0 → σ 0=0 → HasDerivAt A A' 0 → HasDerivAt L L' 0 →
      HasDerivAt σ σ' 0 → HasDerivAt ξ ξ' 0 → Metric.ball (ξ 0) d⊆Ω →
      CutoffInitialTaylorProperty f g (A 0) (ξ 0) d (Real.exp (-L 0)) η hd →
      (∀h,ContDiff ℝ 4 (cutoffInitialFamily
        (fun h x=>A 0*f h (‖x-ξ 0‖/Real.exp (-L 0))) (ξ 0) d hd η h)) →
      ∀ H:ℝ→V2→ℝ,
      (∀ᶠ t in 𝓝 (0:ℝ),ContinuousOn (H t) (closure Ω) ∧ HarmonicOnNhd (H t) Ω ∧
        EqOn (H t) (fun x=>A t*f (σ t) (Real.exp (L t)*‖x-ξ t‖)) (frontier Ω)) →
      let G:=cutoffInitialFamily (fun h x=>A 0*f h (‖x-ξ 0‖/Real.exp (-L 0)))
        (ξ 0) d hd η
      let D:=fun x=>exteriorCutoff (ξ 0) d hd x*(A 0*g (‖x-ξ 0‖/Real.exp (-L 0)))
      let V:=fun x=>(A'/A 0)*G 0 x+
        fderiv ℝ (G 0) x (L' • (x-ξ 0)-ξ')+σ'*D x
      ∃ HD:V2→ℝ,IsWeakHarmonic Ω HD ∧
        DeGiorgi.MemH01 (fun x=>HD x-V x) Ω ∧
        ContDiffOn ℝ 1 HD (closure Ω) ∧ EqOn HD V (frontier Ω) ∧
        (∀M:ℝ,0≤M → (∀x∈closure Ω,∀n:ℕ,n≤2 → ‖iteratedFDeriv ℝ n V x‖≤M) →
          ∀x∈closure Ω,|HD x|+‖fderivWithin ℝ HD (closure Ω) x‖≤C*M) ∧
        (∀x∈closure Ω,HasDerivAt (fun t=>H t x) (HD x) 0 ∧
          HasDerivAt (fun t=>fderivWithin ℝ (H t) (closure Ω) x)
            (fderivWithin ℝ HD (closure Ω) x) 0) ∧
        ∀ (X:ℝ→V2) (v:V2),HasDerivAt X v 0 → X 0∈Ω →
          HasDerivAt (fun t=>H t (X t))
            (HD (X 0)+fderivWithin ℝ (H 0) (closure Ω) (X 0) v) 0 ∧
          HasDerivAt (fun t=>fderiv ℝ (H t) (X t))
            (fderiv ℝ HD (X 0)+fderiv ℝ (fderiv ℝ (H 0)) (X 0) v) 0 := by
  obtain ⟨C,hC,hmain⟩ := moving_harmonic_C1_parameter_derivative hΩ hb hgraph
  refine ⟨C,hC,?_⟩
  intro f g A L σ ξ A' L' σ' ξ' d η hd hη hA0 hs0 hA hL hs hξ hball hTaylor hG4 H hH
  let G:=cutoffInitialFamily (fun h x=>A 0*f h (‖x-ξ 0‖/Real.exp (-L 0))) (ξ 0) d hd η
  let D:=fun x=>exteriorCutoff (ξ 0) d hd x*(A 0*g (‖x-ξ 0‖/Real.exp (-L 0)))
  obtain ⟨_hG2,_hG03,hD,hT⟩ := hTaylor
  let a:=fun t:ℝ=>A t/A 0
  let q:=tailAffineGeometry L ξ
  have ha0 : a 0=1 := div_self hA0
  have ha : HasDerivAt a (A'/A 0) 0 := hA.div_const (A 0)
  have hq : HasDerivAt q (L',-L' • ξ 0-ξ') 0 := tailAffineGeometry_hasDerivAt L ξ L' ξ' hL hξ
  have hηnear : ∀ᶠ t in 𝓝 (0:ℝ),|σ t|≤η := by
    have ht := hs.continuousAt.norm.eventually (Iio_mem_nhds (show ‖σ 0‖ < η by simpa only [hs0,norm_zero] using hη))
    filter_upwards [ht] with t ht
    simpa only [Real.norm_eq_abs] using ht.le
  have htrace : ∀ᶠ t in 𝓝 (0:ℝ),ContinuousOn (H t) (closure Ω) ∧ HarmonicOnNhd (H t) Ω ∧
      EqOn (H t) (fun x=>a t*G (σ t) ((q t).1 • x+(q t).2)) (frontier Ω) := by
    filter_upwards [hH,hηnear,tailAffineGeometry_cutoff_eventually hΩ hd L ξ
      hL.continuousAt hξ.continuousAt hball] with t ht hst hcut
    refine ⟨ht.1,ht.2.1,?_⟩
    intro x hx
    rw [ht.2.2 hx]
    change A t*f (σ t) (Real.exp (L t)*‖x-ξ t‖)=
      (A t/A 0)*(exteriorCutoff (ξ 0) d hd ((q t).1 • x+(q t).2)*
        (if |σ t|≤η then A 0*f (σ t) (‖(q t).1 • x+(q t).2-ξ 0‖/Real.exp (-L 0))
          else A 0*f 0 (‖(q t).1 • x+(q t).2-ξ 0‖/Real.exp (-L 0))))
    rw [if_pos hst,hcut x hx,one_mul,tailAffineGeometry_radius]
    field_simp
  have hout := hmain G D hG4 hD hT a σ q (A'/A 0) σ' (L',-L' • ξ 0-ξ')
    ha0 hs0 (tailAffineGeometry_zero L ξ) ha hs hq H htrace
  have hv (x:V2) : L' • x+(-L' • ξ 0-ξ')=L' • (x-ξ 0)-ξ' := by
    simp only [smul_sub,neg_smul]
    abel
  simp only [hv] at hout
  obtain ⟨HD,hDw,hDt,hD1,hDb,hBd,hFixed⟩ := hout
  refine ⟨HD,hDw,hDt,hD1,hDb,hBd,hFixed,?_⟩
  let Ft:=fun t:ℝ=>fun x:V2=>a t*G (σ t) ((q t).1 • x+(q t).2)
  let V:=fun x:V2=>(A'/A 0)*G 0 x+fderiv ℝ (G 0) x (L' • (x-ξ 0)-ξ')+σ'*D x
  have hFt4 (t:ℝ) : ContDiff ℝ 4 (Ft t) :=
    contDiff_const.mul ((hG4 (σ t)).comp ((contDiff_id.const_smul (q t).1).add contDiff_const))
  have hG03 : ContDiff ℝ 3 (G 0) := (hG4 0).of_le (by norm_num)
  have hV : ContDiff ℝ 2 V := by
    have hVs := parameter_direction_contDiff_two (affineAmplitudeFamily (G 0))
      (affineAmplitudeFamily_contDiff _ hG03) (1,(1,0)) (A'/A 0,(L',-L' • ξ 0-ξ'))
    simp_rw [affineAmplitudeFamily_direction (G 0) hG03, hv] at hVs
    exact hVs.add (contDiff_const.mul hD)
  have hlocal : ∀ᶠ t in 𝓝 (0:ℝ),IsWeakHarmonic Ω (H t) ∧
      DeGiorgi.MemH01 (fun x=>H t x-Ft t x) Ω ∧ ContDiffOn ℝ 1 (H t) (closure Ω) := by
    filter_upwards [htrace] with t ht
    have hh := harmonic_smooth_trace_memH01 hΩ hb hgraph ht.1 ht.2.1 (hFt4 t) ht.2.2
    exact ⟨hh.1,hh.2.1,hh.2.2.of_le (by norm_num)⟩
  have hTaylorFt : ∀ε:ℝ,0 < ε → ∀ᶠ t in 𝓝 (0:ℝ),∀x∈closure Ω,∀n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>Ft t y-Ft 0 y-t*V y) x‖≤ε*|t| := by
    intro ε hε
    have hh := moving_affine_two_jet_taylor G D (fun h=>(hG4 h).of_le (by norm_num))
      hG03 hD hT a σ q (A'/A 0) σ' (L',-L' • ξ 0-ξ') ha0 hs0
      (tailAffineGeometry_zero L ξ) ha hs hq (closure Ω) hb.isCompact_closure ε hε
    simpa only [Ft,V,ha0,hs0,q,tailAffineGeometry_zero,one_smul,add_zero,one_mul,hv] using hh
  intro X v hX hx
  refine ⟨harmonic_family_moving_hasDerivAt hΩ hb hgraph Ft V H HD
    (fun t=>(hFt4 t).of_le (by norm_num)) hV hlocal hDw hDt hD1.continuousOn hTaylorFt X v hX hx,?_⟩
  exact harmonic_family_moving_gradient hΩ hb hgraph Ft V H HD
    (fun t=>(hFt4 t).of_le (by norm_num)) hV hlocal hH.self_of_nhds.2.1
    hDw hDt hD1 hTaylorFt X v hX hx

end PlanarArxiv.Construction
