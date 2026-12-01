import TransportRadialCutoffTaylor
import TransportUniformTailTaylor
import TransportUniformTailMixed
import ProjectionLogFourthJets
import FiniteTailOriginalUniform

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace RadialPower.Transport
open ProjectionSpatial ProjectionTail

def CutoffInitialTaylorProperty (f:ℝ→ℝ→ℝ) (g:ℝ→ℝ)
    (A:ℝ) (ξ:Plane) (d δ η:ℝ) (hd:0 < d) : Prop :=
  let F:=fun h:ℝ=>fun x:Plane=>A*f h (‖x-ξ‖/δ)
  let D:=fun x:Plane=>A*g (‖x-ξ‖/δ)
  let G:=cutoffInitialFamily F ξ d hd η
  let V:=fun x=>exteriorCutoff ξ d hd x*D x
  (∀h,ContDiff ℝ 2 (G h)) ∧ ContDiff ℝ 3 (G 0) ∧ ContDiff ℝ 2 V ∧
  ∀K:Set Plane,IsCompact K → ∀ε:ℝ,0 < ε → ∀ᶠ h in 𝓝 (0:ℝ),∀x∈K,∀n:ℕ,n≤2 →
    ‖iteratedFDeriv ℝ n (fun y=>G h y-G 0 y-h*V y) x‖≤ε*|h|

/-- The same actual original tail family admits a fixed cutoff Taylor
model. P and the initial neighbourhood precede every scale and compact set. -/
theorem uniform_actual_cutoff_tail_initial_taylor {k₀ k₁ m l u:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0 < k₀)
    (hk:k₀≤k₁) (hm:2 < m) :
    ∃ P η:ℝ,1 < P ∧ 0 < η ∧ ∀ p κ s:ℝ,
      P≤p → κ∈Icc k₀ k₁ → s∈Icc l u → ∀ A:ℝ,∀ ξ:Plane,∀ d δ:ℝ,
      ∀ hd:0 < d,0 < δ → δ < d/4 →
      CutoffInitialTaylorProperty (fun h r=>originalValueTailU (p,(κ,s+h)) r)
        (fun r=>deriv (fun τ=>originalValueTailU (p,(κ,τ)) r) s) A ξ d δ η hd ∧
      CutoffInitialTaylorProperty (fun h r=>originalValueTailV (p,(κ,s+h)) r)
        (fun r=>deriv (fun τ=>originalValueTailV (p,(κ,τ)) r) s) A ξ d δ η hd := by
  obtain ⟨P₀,η,B,hP₀,hη,hB,hraw⟩ :=
    ExpansionParameterInterval.uniform_original_tail_initial_taylor hJ hk₀ hk hm
  obtain ⟨P₁,C,hP₁,_hC,hmixed⟩ :=
    ExpansionParameterInterval.uniform_original_tail_initial_two_jet hJ hk₀ hk hm
  obtain ⟨P₂,D,_hP₂,_hD,hfour⟩ := uniform_actual_log_remainder_four_jets hJ hk₀ hm
  refine ⟨max P₀ (max P₁ P₂),η,hP₀.trans_le (le_max_left _ _),hη,?_⟩
  intro p κ s hp hκ hs A ξ d δ hd hδ hδd
  have hp₀ := (le_max_left P₀ (max P₁ P₂)).trans hp
  have hp₁ := (le_max_left P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hp)
  have hp₂ := (le_max_right P₁ P₂).trans ((le_max_right P₀ (max P₁ P₂)).trans hp)
  obtain ⟨hp1,hq1,_hst,hdu,hdv,_hint,_hbnd⟩ := hmixed p κ s hp₁ hκ hs
  obtain ⟨_hp2,_hq2,_hst2,hfj⟩ := hfour p κ s hp₂ hκ hs
  let a:=globalPowerSolution p (κ*p) s hp1 hq1
  have heU : originalValueTailU (p,(κ,s))=logTailRemainder a.u (massA a) (tailC a) := by
    funext r
    exact (original_tail_maps_eq_actual p κ s hp1 hq1 r).1
  have heV : originalValueTailV (p,(κ,s))=logTailRemainder a.v (massB a) (tailD a) := by
    funext r
    exact (original_tail_maps_eq_actual p κ s hp1 hq1 r).2.1
  have hfU : ContDiffOn ℝ 3 (originalValueTailU (p,(κ,s))) (Ioi 1) := by
    rw [heU]
    intro r hr
    exact ((hfj a r hr.le).1.of_le (by norm_num)).contDiffWithinAt
  have hfV : ContDiffOn ℝ 3 (originalValueTailV (p,(κ,s))) (Ioi 1) := by
    rw [heV]
    intro r hr
    exact ((hfj a r hr.le).2.1.of_le (by norm_num)).contDiffWithinAt
  constructor
  · unfold CutoffInitialTaylorProperty
    apply radial_cutoff_initial_two_jet_taylor
      (fun h r=>originalValueTailU (p,(κ,s+h)) r)
      (fun r=>deriv (fun τ=>originalValueTailU (p,(κ,τ)) r) s)
      ξ A d δ η m B hd hδ hδd hη hm hB
    · simpa only [add_zero] using hfU
    · exact hdu
    · intro h hh
      simpa only [add_zero] using (hraw p κ s hp₀ hκ hs h hh).1
    · intro h hh r hr n hn
      simpa only [add_zero] using (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((hraw p κ s hp₀ hκ hs h hh).2.2 r hr n hn)
  · unfold CutoffInitialTaylorProperty
    apply radial_cutoff_initial_two_jet_taylor
      (fun h r=>originalValueTailV (p,(κ,s+h)) r)
      (fun r=>deriv (fun τ=>originalValueTailV (p,(κ,τ)) r) s)
      ξ A d δ η m B hd hδ hδd hη hm hB
    · simpa only [add_zero] using hfV
    · exact hdv
    · intro h hh
      simpa only [add_zero] using (hraw p κ s hp₀ hκ hs h hh).2.1
    · intro h hh r hr n hn
      simpa only [add_zero] using (le_add_of_nonneg_left (abs_nonneg _)).trans
        ((hraw p κ s hp₀ hκ hs h hh).2.2 r hr n hn)

end RadialPower.Transport
