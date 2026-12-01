import TransportPhysicalTailParameterTaylor
import TransportActualHarmonicTailParameter
import TransportSpatialJetParameter

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionSpatial ProjectionCell
local notation "V2" => EuclideanSpace ℝ (Fin 2)

def selectedMovingCutoff (b : Bool) (p κ s d η : ℝ) (hd : 0<d)
    (L σ : ℝ→ℝ) (ξ : ℝ→V2) (t : ℝ) (x : V2) : ℝ :=
  (selectedTailAmplitude b p κ (L t)/selectedTailAmplitude b p κ (L 0))*
    cutoffInitialFamily (fun h y => selectedTailAmplitude b p κ (L 0)*
      selectedOriginalTail b (p,(κ,s+h)) (‖y-ξ 0‖/Real.exp (-L 0)))
      (ξ 0) d hd η (σ t-s)
      ((tailAffineGeometry L ξ t).1 • x+(tailAffineGeometry L ξ t).2)

/-- Both the value and actual ordinary spatial gradient of the regularized
physical finite tail are parameter differentiable, from the true initial
profile Taylor theorem. No joint differentiability assumption is used. -/
theorem uniform_actual_cutoff_first_jet_parameter
    {k₀ k₁ m l u : ℝ} (hJ : ExpansionParameterInterval k₀ k₁ m l u)
    (hk₀ : 0<k₀) (hk : k₀≤k₁) (hm : 2 < m) :
    ∃ P η : ℝ,0<P ∧ 0<η ∧ ∀ p κ s : ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → ∀ b : Bool,
      ∀ L σ : ℝ→ℝ, ∀ ξ : ℝ→V2, ∀ L' σ' : ℝ, ∀ ξ' : V2, ∀ d : ℝ, ∀ hd : 0<d,
      σ 0=s → HasDerivAt L L' 0 → HasDerivAt σ σ' 0 → HasDerivAt ξ ξ' 0 →
      Real.exp (-L 0)<d/4 →
      let G := fun x => exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
        selectedOriginalTail b (p,(κ,s)) (‖x-ξ 0‖/Real.exp (-L 0)))
      let D := fun x => exteriorCutoff (ξ 0) d hd x*(selectedTailAmplitude b p κ (L 0)*
        deriv (fun τ => selectedOriginalTail b (p,(κ,τ)) (‖x-ξ 0‖/Real.exp (-L 0))) s)
      let V := fun x => (selectedTailLogSlope b p κ*L')*G x+
        fderiv ℝ G x (L' • (x-ξ 0)-ξ')+σ'*D x
      ContDiff ℝ 2 V ∧ ∀ x : V2,
      HasDerivAt (fun t => selectedMovingCutoff b p κ s d η hd L σ ξ t x) (V x) 0 ∧
      HasDerivAt (fun t => fderiv ℝ (selectedMovingCutoff b p κ s d η hd L σ ξ t) x)
        (fderiv ℝ V x) 0 := by
  obtain ⟨P₀,η,hP₀,hη,hTaylor⟩ := uniform_actual_cutoff_tail_initial_taylor hJ hk₀ hk hm
  let P := max P₀ (max 3 (3/k₀))
  refine ⟨P,η,(zero_lt_one.trans hP₀).trans_le (le_max_left _ _),hη,?_⟩
  intro p κ s hp hκ hs b L σ ξ L' σ' ξ' d hd hs0 hL hσ hξ hscale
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
  have hout := physical_cutoff_parameter_two_jet_taylor f g A L (fun t => σ t-s) ξ
    ((selectedTailLogSlope b p κ*L')*A 0) L' σ' ξ' d η hd hA0pos.ne'
    (by simp only [hs0,sub_self]) hA hL (hσ.sub_const s) hξ hT hF4
  have hzero : |(0:ℝ)|≤η := by simpa only [abs_zero] using hη.le
  have hbase : cutoffInitialFamily (fun h x=>A 0*f h (‖x-ξ 0‖/Real.exp (-L 0)))
      (ξ 0) d hd η 0=(fun x=>exteriorCutoff (ξ 0) d hd x*(A 0*
        selectedOriginalTail b (p,(κ,s)) (‖x-ξ 0‖/Real.exp (-L 0)))) := by
    funext x
    simp only [cutoffInitialFamily,if_pos hzero,f,add_zero]
  have hratio : (selectedTailLogSlope b p κ*L')*A 0/A 0=selectedTailLogSlope b p κ*L' :=
    mul_div_cancel_right₀ _ hA0pos.ne'
  obtain ⟨hFt,hV,hTt⟩ := hout
  constructor
  · simpa only [hbase,hratio,A,g] using hV
  intro x
  have hx := spatial_two_jet_taylor_hasDerivAt _ _ x
    (fun t => ((hFt t).of_le (by norm_num)).contDiffAt) hV.contDiffAt (by
      intro ε hε
      filter_upwards [hTt {x} (isCompact_singleton) ε hε] with t ht
      intro n hn
      simpa only [Pi.sub_def,Pi.smul_def,smul_eq_mul] using
        ht x (mem_singleton x) n (by omega))
  delta selectedMovingCutoff
  simpa only [hbase,hratio,A,g,f] using hx

end RadialPower.Transport