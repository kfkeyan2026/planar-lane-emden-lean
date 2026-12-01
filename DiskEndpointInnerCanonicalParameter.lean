import DiskEndpointInnerPhysicalProfiles
import DiskEndpointInnerHeightClassification

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter MeasureTheory PlanarRadial RadialShooting RadialPower DiskRadialFamily
open scoped Topology
namespace DiskEndpointInner

def heightParameter (H : ℝ) (hH : Real.exp 1 ≤ H) : ℝ :=
  Classical.choose (endpoint_parameter_exists_unique hH)

theorem heightParameter_pos (H : ℝ) (hH : Real.exp 1 ≤ H) : 0 < heightParameter H hH :=
  Classical.choose (Classical.choose_spec (endpoint_parameter_exists_unique hH))

def heightProfile (H : ℝ) (hH : Real.exp 1 ≤ H) : EndpointRadial.Solution (heightParameter H hH) :=
  EndpointRadial.globalSolution (heightParameter H hH) (heightParameter_pos H hH).le

theorem heightParameter_spec (H : ℝ) (hH : Real.exp 1 ≤ H) :
    EndpointRadial.massB (heightProfile H hH)=ENNReal.ofReal (2*Real.exp 1/H) ∧
    ∀σ : ℝ,∀hσ : 0 ≤ σ,
      EndpointRadial.massB (EndpointRadial.globalSolution σ hσ)=ENNReal.ofReal (2*Real.exp 1/H) →
      σ=heightParameter H hH :=
  Classical.choose_spec (Classical.choose_spec (endpoint_parameter_exists_unique hH))

theorem actual_heightParameter_tendsto (z : ℕ → Exponents)
    (hp : Tendsto (fun n => exponentP (z n)) atTop atTop)
    (hq : Tendsto (fun n => exponentQ (z n)) atTop atTop)
    (hr : Tendsto (fun n => exponentQ (z n)/exponentP (z n)) atTop atTop)
    {H : ℝ} (hH : Real.exp 1 ≤ H) (hN : Tendsto (fun n => centerN (z n)) atTop (𝓝 H)) :
    Tendsto (fun n => centralTau (z n)) atTop (𝓝 (heightParameter H hH)) := by
  obtain ⟨σ,hσ,hm,ht⟩ := actual_finite_parameter_limit z hp hq hr hN
  rwa [(heightParameter_spec H hH).2 σ hσ.le hm] at ht

theorem heightParameter_integral (H : ℝ) (hH : Real.exp 1 ≤ H) :
    heightParameter H hH*(∫r in Ioi 0,r*Real.exp ((heightProfile H hH).z r))=2*Real.exp 1/H := by
  obtain ⟨z,hp,hq,hr,hheight⟩ := actual_exact_height_path hH
  have hN : Tendsto (fun n => centerN (z n)) atTop (𝓝 H) := by
    simpa only [hheight] using (tendsto_const_nhds (x:=H) (f:=(atTop : Filter ℕ)))
  exact (actual_finite_parameter_identification z hp hq hr hN (heightParameter_pos H hH).le
    (actual_heightParameter_tendsto z hp hq hr hH hN) (heightProfile H hH)).2.2

theorem heightParameter_endpoint_properties (H : ℝ) (hH : Real.exp 1 ≤ H) :
    extendedRadialMass (heightProfile H hH).w=⊤ ∧
    (H=Real.exp 1 → EndpointRadial.massB (heightProfile H hH)=2) ∧
    (Real.exp 1 < H → 0 < EndpointRadial.massB (heightProfile H hH) ∧
      EndpointRadial.massB (heightProfile H hH)<2) := by
  have hH0 := (Real.exp_pos 1).trans_le hH
  have hval : 2*Real.exp 1/H ≤ 2 := (div_le_iff₀ hH0).mpr (by linarith)
  have hb : EndpointRadial.massB (heightProfile H hH) ≤ 2 := by
    rw [(heightParameter_spec H hH).1]
    exact_mod_cast ENNReal.ofReal_le_ofReal hval
  refine ⟨companion_mass_infinite_of_massB_le_two _ (heightParameter_pos H hH).le hb,?_,?_⟩
  · intro he
    rw [(heightParameter_spec H hH).1,he,mul_div_cancel_right₀ _ (Real.exp_pos 1).ne']
    norm_num
  · intro he
    rw [(heightParameter_spec H hH).1]
    refine ⟨ENNReal.ofReal_pos.mpr (div_pos (by positivity) hH0),?_⟩
    have hv : 2*Real.exp 1/H < 2 := (div_lt_iff₀ hH0).mpr (by linarith)
    exact_mod_cast (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<2)).mpr hv

theorem heightCoordinate_zero : heightCoordinate (Real.exp 1)=0 := by
  simp [heightCoordinate,(Real.exp_pos 1).ne']

theorem heightCoordinate_endpoint_cases {H L : ℝ} (hH : Real.exp 1 ≤ H)
    (he : heightCoordinate H=L) :
    (L=0 → H=Real.exp 1) ∧ (0<L → Real.exp 1 < H) := by
  constructor
  · intro hL
    exact heightCoordinate_strictMono.injOn hH
      (by simp) (he.trans (hL.trans heightCoordinate_zero.symm))
  · intro hL
    apply lt_of_le_of_ne hH
    intro hh
    rw [←hh,heightCoordinate_zero] at he
    linarith

end DiskEndpointInner
