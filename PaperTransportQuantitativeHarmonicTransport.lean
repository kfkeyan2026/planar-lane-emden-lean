import TransportPhysicalHarmonicDatumBound
import PaperTransportActualHarmonicTailParameter
import PaperTransportHarmonicTraceLifting
import PaperTransportWeakC2Lifting
import ProjectionBoundaryAnnulus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open ProjectionCell ProjectionSpatial ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Actual harmonic tails have genuine parameter derivatives, with the
physical exponentially small bound proved from their literal boundary data.
The constants precede all profiles, centres and velocities. -/
theorem uniform_actual_harmonic_transport_bound
    {Ω : Set Plane} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀ x∈frontier Ω, C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u d M : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0 < k₀) (hk : k₀≤k₁) (hm : 2 < m) (hd : 0 < d) (hM : 0≤M) :
    ∃ P C : ℝ, 0<P ∧ 0<C ∧ ∀ p κ s ell : ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → |ell|≤M →
      ∀ b : Bool, ∀ L σ : ℝ→ℝ, ∀ ξ : ℝ→Plane, ∀ L' σ' : ℝ, ∀ ξ' : Plane,
      L 0=p*concentrationRate κ+ell → σ 0=s →
      HasDerivAt L L' 0 → HasDerivAt σ σ' 0 → HasDerivAt ξ ξ' 0 →
      Metric.ball (ξ 0) d⊆Ω → ∀ H : ℝ→Plane→ℝ,
      (∀ᶠ t in 𝓝 (0:ℝ), ContinuousOn (H t) (closure Ω) ∧ HarmonicOnNhd (H t) Ω ∧
        EqOn (H t) (fun x => selectedTailAmplitude b p κ (L t)*
          selectedOriginalTail b (p,(κ,σ t)) (Real.exp (L t)*‖x-ξ t‖)) (frontier Ω)) →
      ∃ HD : Plane→ℝ,
        (∀ x∈closure Ω, HasDerivAt (fun t => H t x) (HD x) 0 ∧
          HasDerivAt (fun t => fderivWithin ℝ (H t) (closure Ω) x)
            (fderivWithin ℝ HD (closure Ω) x) 0) ∧
        (∀ x∈closure Ω, |HD x|+‖fderivWithin ℝ HD (closure Ω) x‖ ≤
          C*(|L'|+‖ξ'‖+|σ'|)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
        (∀ x∈closure Ω, |H 0 x|+‖fderivWithin ℝ (H 0) (closure Ω) x‖ ≤
          C*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p) ∧
        ∀ (X : ℝ→Plane) (w : Plane), HasDerivAt X w 0 → X 0∈Ω →
          HasDerivAt (fun t => H t (X t)) (deriv (fun t => H t (X t)) 0) 0 ∧
          |H 0 (X 0)|+|deriv (fun t => H t (X t)) 0| ≤
            C*(1+|L'|+‖ξ'‖+|σ'|+‖w‖)*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p := by
  obtain ⟨R,_hR,hR⟩ := bounded_domain_uniform_radius hb
  obtain ⟨P₀,C₀,hP₀,hC₀,hparam⟩ := uniform_actual_harmonic_tail_parameter hΩ hb hgraph hJ hk₀ hk hm
  obtain ⟨P₁,C₁,_hP₁,hC₁,hdatum⟩ := uniform_physical_harmonic_datum_bound (R:=R) hJ hk₀ hk hm hd hM
  obtain ⟨P₂,C₂,_hP₂,hC₂,hcut⟩ := uniform_physical_cutoff_tail_jets (R:=R) hJ hk₀ hk hm hd hM
  obtain ⟨K,hK,hbase⟩ := weak_two_jet_harmonic_C1_bound hΩ hb hgraph
  have hlo : 0 < k₀/(2*(1+k₁)) := by have hh:=hk₀.trans_le hk; positivity
  obtain ⟨P₃,_hP₃,hscale⟩ := uniform_physical_scale_small (E:=M) hlo (show 0<d/8 by positivity)
  let C := C₀*C₁+K*C₂
  refine ⟨max P₀ (max P₁ (max P₂ (max P₃ (max 3 (3/k₀))))),C,
    hP₀.trans_le (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro p κ s ell hp hκ hs hell b L σ ξ L' σ' ξ' hL0 hs0 hL hσ hξ hball H hH
  have hp₀ := (le_max_left P₀ _).trans hp
  have hrest := (le_max_right P₀ _).trans hp
  have hp₁ := (le_max_left P₁ _).trans hrest
  have hrest₂ := (le_max_right P₁ _).trans hrest
  have hp₂ := (le_max_left P₂ _).trans hrest₂
  have hrest₃ := (le_max_right P₂ _).trans hrest₂
  have hp₃ := (le_max_left P₃ _).trans hrest₃
  have hrest₄ := (le_max_right P₃ _).trans hrest₃
  have hp3 : 3≤p := (le_max_left 3 (3/k₀)).trans hrest₄
  have hp0 : 0<p := by linarith
  have hp2 : 2<p := by linarith
  have hq2 : 2<κ*p := by
    have hh := (div_le_iff₀ hk₀).mp ((le_max_right 3 (3/k₀)).trans hrest₄)
    nlinarith [mul_le_mul_of_nonneg_right hκ.1 hp0.le]
  obtain ⟨_,hlam,_⟩ := concentrationRate_compact_bounds hk₀ hκ
  have hδ : Real.exp (-L 0)<d/4 := by
    have hh := (hscale p (concentrationRate κ) ell hp₃ hlam hell).2
    rw [hL0]
    linarith
  let e := (Real.exp (-(p*concentrationRate κ)))^(m-2)/p
  let vel := |L'|+‖ξ'‖+|σ'|
  have he : 0≤e := by dsimp [e]; positivity
  have hvel : 0≤vel := by dsimp [vel]; positivity
  let G := fun x : Plane => exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
    selectedOriginalTail b (p,(κ,s)) (‖x-ξ 0‖/Real.exp (-L 0)))
  let D := fun x : Plane => exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
    deriv (fun τ => selectedOriginalTail b (p,(κ,τ)) (‖x-ξ 0‖/Real.exp (-L 0))) s)
  let V := fun x => (selectedTailLogSlope b p κ*L')*G x+
    fderiv ℝ G x (L' • (x-ξ 0)-ξ')+σ'*D x
  have hξΩ : ξ 0∈Ω := hball (Metric.mem_ball_self hd)
  have hVjets : ∀x∈closure Ω, ∀n : ℕ, n≤2 → ‖iteratedFDeriv ℝ n V x‖≤C₁*vel*e := by
    intro x hx n hn
    have hh := hdatum p κ s ell hp₁ hκ hs hell b (ξ 0) L' σ' ξ' x (hR (ξ 0) hξΩ x hx) n hn
    dsimp only [V,G,D]
    rw [hL0]
    convert hh using 1 <;> first | rfl | (dsimp [vel,e]; ring)
  obtain ⟨HD,_hDw,_hDt,_hDc,_hDb,hHD,hFixed,hMoving⟩ :=
    hparam p κ s hp₀ hκ hs b L σ ξ L' σ' ξ' d hd hs0 hL hσ hξ hball hδ H hH
  have hHDsmall : ∀x∈closure Ω, |HD x|+‖fderivWithin ℝ HD (closure Ω) x‖≤C₀*C₁*vel*e := by
    intro x hx
    have hh := hHD (C₁*vel*e) (by positivity) hVjets x hx
    convert hh using 1; ring
  have hG4 : ContDiff ℝ 4 G := by
    apply exterior_product_annular_contDiff hd
    intro x hx
    have hn : ContDiffAt ℝ 4 (fun y : Plane => ‖y-ξ 0‖/Real.exp (-L 0)) x :=
      ((contDiffAt_norm ℝ (norm_pos_iff.mp (by linarith : 0<‖x-ξ 0‖))).comp x
        (contDiffAt_id.sub contDiffAt_const)).div_const _
    have hr : 0<‖x-ξ 0‖/Real.exp (-L 0) := div_pos (by linarith) (Real.exp_pos _)
    have hh := original_value_tail_contDiff_four hp2 hq2 s
    cases b
    · simp only [selectedOriginalTail,Bool.false_eq_true,if_false]
      exact contDiffAt_const.mul (((hh.2 _ hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).comp x hn)
    · simp only [selectedOriginalTail,if_true]
      exact contDiffAt_const.mul (((hh.1 _ hr).contDiffAt (isOpen_Ioi.mem_nhds hr)).comp x hn)
  have hGjets : ∀x∈closure Ω, ∀n : ℕ, n≤2 → ‖iteratedFDeriv ℝ n G x‖≤C₂*e := by
    intro x hx n hn
    have hh := (hcut p κ s ell hp₂ hκ hs hell (ξ 0)).2.2.2.2.1 x (hR (ξ 0) hξΩ x hx) n (by omega)
    have hbnd := hh
    have heq : C₂*(Real.exp (-(p*concentrationRate κ)))^(m-2)/p=C₂*e := by
      dsimp [e]
      ring
    rw [heq] at hbnd
    cases b
    · exact (le_add_of_nonneg_left (norm_nonneg _)).trans (by simpa only [G,hL0,selectedOriginalTail,
        selectedTailAmplitude,Bool.false_eq_true,if_false] using hbnd)
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans (by simpa only [G,hL0,selectedOriginalTail,
        selectedTailAmplitude,if_true] using hbnd)
  have hH0 := hH.self_of_nhds
  have htrace : EqOn (H 0) G (frontier Ω) := by
    have hc := exterior_product_eq_on_boundary hΩ hd hball (fun x => selectedTailAmplitude b p κ (L 0)*
      selectedOriginalTail b (p,(κ,s)) (‖x-ξ 0‖/Real.exp (-L 0)))
    intro x hx
    rw [hH0.2.2 hx,hs0]
    dsimp only [G]
    have hc' := hc hx
    dsimp only at hc'
    rw [hc']
    simp only [Real.exp_neg,div_inv_eq_mul,mul_comm]
  have hweak := harmonic_smooth_trace_memH01 hΩ hb hgraph hH0.1 hH0.2.1 hG4 htrace
  have hHsmall := (hbase G (hG4.of_le (by norm_num)) (C₂*e) (by positivity)
    hGjets (H 0) hweak.1 hweak.2.1 hH0.1).2
  have hcoef₀ : C₀*C₁≤C := by dsimp [C]; nlinarith [mul_pos hK hC₂]
  have hcoef₂ : K*C₂≤C := by dsimp [C]; nlinarith [mul_pos hC₀ hC₁]
  have hDb : ∀x∈closure Ω, |HD x|+‖fderivWithin ℝ HD (closure Ω) x‖≤C*vel*e := by
    intro x hx
    exact (hHDsmall x hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef₀ hvel) he)
  have hHb : ∀x∈closure Ω, |H 0 x|+‖fderivWithin ℝ (H 0) (closure Ω) x‖≤C*e := by
    intro x hx
    have hh : |H 0 x|+‖fderivWithin ℝ (H 0) (closure Ω) x‖≤K*C₂*e := by
      convert hHsmall x hx using 1; ring
    exact hh.trans (mul_le_mul_of_nonneg_right hcoef₂ he)
  refine ⟨HD,hFixed,?_,?_,?_⟩
  · intro x hx
    convert hDb x hx using 1; dsimp [vel,e]; ring
  · intro x hx
    convert hHb x hx using 1; dsimp [e]; ring
  · intro X w hX hx
    have hder := hMoving X w hX hx
    refine ⟨hder.deriv ▸ hder,?_⟩
    rw [hder.deriv]
    have hd := hDb (X 0) (subset_closure hx)
    have hh := hHb (X 0) (subset_closure hx)
    have hop : |fderivWithin ℝ (H 0) (closure Ω) (X 0) w|≤
        ‖fderivWithin ℝ (H 0) (closure Ω) (X 0)‖*‖w‖ := by
      simpa only [Real.norm_eq_abs] using (fderivWithin ℝ (H 0) (closure Ω) (X 0)).le_opNorm w
    have hsum := abs_add_le (HD (X 0)) (fderivWithin ℝ (H 0) (closure Ω) (X 0) w)
    have hgrad : ‖fderivWithin ℝ (H 0) (closure Ω) (X 0)‖≤C*e := by
      linarith [abs_nonneg (H 0 (X 0))]
    have hprod := mul_le_mul_of_nonneg_right hgrad (norm_nonneg w)
    have hbnd : |H 0 (X 0)|+|HD (X 0)+fderivWithin ℝ (H 0) (closure Ω) (X 0) w|≤
        C*(1+vel+‖w‖)*e := by
      nlinarith [norm_nonneg (fderivWithin ℝ HD (closure Ω) (X 0)),
        norm_nonneg (fderivWithin ℝ (H 0) (closure Ω) (X 0))]
    convert hbnd using 1; dsimp [vel,e]; ring

end PlanarArxiv.Construction
