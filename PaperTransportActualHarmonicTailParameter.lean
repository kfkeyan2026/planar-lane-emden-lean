import PaperTransportPhysicalHarmonicParameter
import TransportAmplitudeNormalization

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
local notation "V2" => EuclideanSpace ℝ (Fin 2)
open ProjectionWeak ProjectionSpatial ProjectionCell SignedGreen ProjectionBoundaryRegularity.ClassicalBridge

def selectedOriginalTail (b:Bool) (z:ℝ×(ℝ×ℝ)) (r:ℝ) : ℝ :=
  if b then originalValueTailU z r else originalValueTailV z r

def selectedTailAmplitude (b:Bool) (p κ L:ℝ) : ℝ :=
  if b then amplitudeU p (κ*p) L/(κ*p) else amplitudeV p (κ*p) L/p

def selectedTailLogSlope (b:Bool) (p κ:ℝ) : ℝ :=
  if b then 2*(p+1)/(p*(κ*p)-1) else 2*(κ*p+1)/(p*(κ*p)-1)

/-- Actual same harmonic tails are parameter differentiable in their
closed-domain first jets. All initial-tail Taylor and smoothness inputs
are discharged using the original finite profiles, with a common P. -/
theorem uniform_actual_harmonic_tail_parameter
    {Ω:Set V2} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u:ℝ} (hJ:ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀:0 < k₀) (hk:k₀≤k₁) (hm:2 < m) :
    ∃ P C:ℝ,0 < P ∧ 0 < C ∧ ∀ p κ s:ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → ∀ b:Bool,
      ∀ L σ:ℝ→ℝ,∀ ξ:ℝ→V2,∀ L' σ':ℝ,∀ ξ':V2,∀ d:ℝ,∀ hd:0 < d,
      σ 0=s → HasDerivAt L L' 0 → HasDerivAt σ σ' 0 → HasDerivAt ξ ξ' 0 →
      Metric.ball (ξ 0) d⊆Ω → Real.exp (-L 0) < d/4 →
      ∀ H:ℝ→V2→ℝ,
      (∀ᶠ t in 𝓝 (0:ℝ),ContinuousOn (H t) (closure Ω) ∧ HarmonicOnNhd (H t) Ω ∧
        EqOn (H t) (fun x=>selectedTailAmplitude b p κ (L t)*
          selectedOriginalTail b (p,(κ,σ t)) (Real.exp (L t)*‖x-ξ t‖)) (frontier Ω)) →
      let G:=fun x=>exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
        selectedOriginalTail b (p,(κ,s)) (‖x-ξ 0‖/Real.exp (-L 0)))
      let D:=fun x=>exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
        deriv (fun τ=>selectedOriginalTail b (p,(κ,τ)) (‖x-ξ 0‖/Real.exp (-L 0))) s)
      let V:=fun x=>(selectedTailLogSlope b p κ*L')*G x+
        fderiv ℝ G x (L' • (x-ξ 0)-ξ')+σ'*D x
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
            (HD (X 0)+fderivWithin ℝ (H 0) (closure Ω) (X 0) v) 0 := by
  obtain ⟨P₀,η,hP₀,hη,hTaylor⟩ := uniform_actual_cutoff_tail_initial_taylor hJ hk₀ hk hm
  obtain ⟨C,hC,hmain⟩ := physical_tail_harmonic_C1_parameter hΩ hb hgraph
  let P:=max P₀ (max 3 (3/k₀))
  refine ⟨P,C,(zero_lt_one.trans hP₀).trans_le (le_max_left _ _),hC,?_⟩
  intro p κ s hp hκ hs b L σ ξ L' σ' ξ' d hd hs0 hL hσ hξ hball hscale H hH
  have hp₀ : P₀≤p := (le_max_left P₀ (max 3 (3/k₀))).trans hp
  have hp3 : 3≤p := (le_max_left 3 (3/k₀)).trans ((le_max_right P₀ _).trans hp)
  have hpk : 3/k₀≤p := (le_max_right 3 (3/k₀)).trans ((le_max_right P₀ _).trans hp)
  have hp2 : 2 < p := by linarith
  have hq2 : 2 < κ*p := by
    have hkp : 3≤k₀*p := by simpa only [mul_comm] using (div_le_iff₀ hk₀).mp hpk
    have hκp := mul_le_mul_of_nonneg_right hκ.1 (by linarith : 0≤p)
    nlinarith
  let A:=fun t:ℝ=>selectedTailAmplitude b p κ (L t)
  let f:=fun h r:ℝ=>selectedOriginalTail b (p,(κ,s+h)) r
  let g:=fun r:ℝ=>deriv (fun τ=>selectedOriginalTail b (p,(κ,τ)) r) s
  have hA0pos : 0 < A 0 := by
    cases b <;> dsimp [A,selectedTailAmplitude]
    · exact div_pos (Real.exp_pos _) (by linarith)
    · exact div_pos (Real.exp_pos _) (by linarith)
  have hA : HasDerivAt A ((selectedTailLogSlope b p κ*L')*A 0) 0 := by
    have ha := Residual.amplitude_curve_hasDerivAt hL p (κ*p)
    cases b
    · simpa only [A,selectedTailAmplitude,selectedTailLogSlope,Bool.false_eq_true,if_false,mul_div_assoc] using
        ha.2.div_const p
    · simpa only [A,selectedTailAmplitude,selectedTailLogSlope,if_true,mul_div_assoc] using
        ha.1.div_const (κ*p)
  have hT : CutoffInitialTaylorProperty f g (A 0) (ξ 0) d (Real.exp (-L 0)) η hd := by
    have hh := hTaylor p κ s hp₀ hκ hs (A 0) (ξ 0) d (Real.exp (-L 0)) hd (Real.exp_pos _) hscale
    cases b
    · exact hh.2
    · exact hh.1
  have hF4 : ∀h,ContDiff ℝ 4 (cutoffInitialFamily
      (fun h x=>A 0*f h (‖x-ξ 0‖/Real.exp (-L 0))) (ξ 0) d hd η h) := by
    intro h
    have hh := cutoff_original_tail_contDiff_four hp2 hq2 s (A 0) (ξ 0) d
      (Real.exp (-L 0)) η hd (Real.exp_pos _) h
    cases b
    · exact hh.2
    · exact hh.1
  have htrace : ∀ᶠ t in 𝓝 (0:ℝ),ContinuousOn (H t) (closure Ω) ∧ HarmonicOnNhd (H t) Ω ∧
      EqOn (H t) (fun x=>A t*f (σ t-s) (Real.exp (L t)*‖x-ξ t‖)) (frontier Ω) := by
    simpa only [A,f,add_sub_cancel] using hH
  have hout := hmain f g A L (fun t=>σ t-s) ξ
    ((selectedTailLogSlope b p κ*L')*A 0) L' σ' ξ' d η hd hη hA0pos.ne'
    (by simp only [hs0,sub_self]) hA hL (hσ.sub_const s) hξ hball hT hF4 H htrace
  have hzero : |(0:ℝ)|≤η := by simpa only [abs_zero] using hη.le
  have hbase : cutoffInitialFamily (fun h x=>A 0*f h (‖x-ξ 0‖/Real.exp (-L 0)))
      (ξ 0) d hd η 0=(fun x=>exteriorCutoff (ξ 0) d hd x*(A 0*
        selectedOriginalTail b (p,(κ,s)) (‖x-ξ 0‖/Real.exp (-L 0)))) := by
    funext x
    simp only [cutoffInitialFamily,if_pos hzero,f,add_zero]
  have hratio : (selectedTailLogSlope b p κ*L')*A 0/A 0=selectedTailLogSlope b p κ*L' :=
    mul_div_cancel_right₀ _ hA0pos.ne'
  simpa only [hbase,hratio,A,g] using hout

end PlanarArxiv.Construction
