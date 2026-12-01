import TransportMovingAffineTaylor
import PaperTransportLocalHarmonicParameter
import PaperTransportHarmonicTraceLifting

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The original classical harmonic family is differentiated from its
moving literal boundary values; its variational trace is derived internally. -/
theorem moving_harmonic_C1_parameter_derivative
    {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x) :
    ∃ C:ℝ,0 < C ∧ ∀ (F:ℝ→E→ℝ) (D:E→ℝ),
      (∀h,ContDiff ℝ 4 (F h)) → ContDiff ℝ 2 D →
      (∀K:Set E,IsCompact K → ∀ε:ℝ,0 < ε → ∀ᶠ h in 𝓝 (0:ℝ),∀x∈K,∀n:ℕ,n≤2 →
        ‖iteratedFDeriv ℝ n (fun y=>F h y-F 0 y-h*D y) x‖≤ε*|h|) →
      ∀ (a σ:ℝ→ℝ) (q:ℝ→ℝ×E) (a' σ':ℝ) (q':ℝ×E),
      a 0=1 → σ 0=0 → q 0=(1,0) →
      HasDerivAt a a' 0 → HasDerivAt σ σ' 0 → HasDerivAt q q' 0 →
      ∀ H:ℝ→E→ℝ,
      (∀ᶠ t in 𝓝 (0:ℝ),ContinuousOn (H t) (closure Ω) ∧ HarmonicOnNhd (H t) Ω ∧
        EqOn (H t) (fun x=>a t*F (σ t) ((q t).1 • x+(q t).2)) (frontier Ω)) →
      let V:=fun y=>a'*F 0 y+fderiv ℝ (F 0) y (q'.1 • y+q'.2)+σ'*D y
      ∃ HD:E→ℝ,IsWeakHarmonic Ω HD ∧
        DeGiorgi.MemH01 (fun x=>HD x-V x) Ω ∧
        ContDiffOn ℝ 1 HD (closure Ω) ∧ EqOn HD V (frontier Ω) ∧
        (∀M:ℝ,0≤M → (∀x∈closure Ω,∀n:ℕ,n≤2 → ‖iteratedFDeriv ℝ n V x‖≤M) →
          ∀x∈closure Ω,|HD x|+‖fderivWithin ℝ HD (closure Ω) x‖≤C*M) ∧
        ∀x∈closure Ω,HasDerivAt (fun t=>H t x) (HD x) 0 ∧
          HasDerivAt (fun t=>fderivWithin ℝ (H t) (closure Ω) x)
            (fderivWithin ℝ HD (closure Ω) x) 0 := by
  obtain ⟨C,hC,hmain⟩ := local_harmonic_C1_parameter_derivative hΩ hb hgraph
  refine ⟨C,hC,?_⟩
  intro F D hF hD hT a σ q a' σ' q' ha0 hs0 hq0 ha hs hq H hH
  let V:=fun y:E=>a'*F 0 y+fderiv ℝ (F 0) y (q'.1 • y+q'.2)+σ'*D y
  let G:=fun t:ℝ=>fun x:E=>a t*F (σ t) ((q t).1 • x+(q t).2)
  have hG4 (t:ℝ) : ContDiff ℝ 4 (G t) :=
    contDiff_const.mul ((hF (σ t)).comp ((contDiff_id.const_smul (q t).1).add contDiff_const))
  have hF03 : ContDiff ℝ 3 (F 0) := (hF 0).of_le (by norm_num)
  have hV : ContDiff ℝ 2 V := by
    have hsmooth := parameter_direction_contDiff_two (affineAmplitudeFamily (F 0))
      (affineAmplitudeFamily_contDiff _ hF03) (1,(1,0)) (a',q')
    simp_rw [affineAmplitudeFamily_direction (F 0) hF03 a' q'] at hsmooth
    exact hsmooth.add (contDiff_const.mul hD)
  apply hmain G V H (fun t=>(hG4 t).of_le (by norm_num)) hV
  · filter_upwards [hH] with t ht
    have hh := harmonic_smooth_trace_memH01 hΩ hb hgraph ht.1 ht.2.1 (hG4 t) ht.2.2
    exact ⟨hh.1,hh.2.1,hh.2.2.of_le (by norm_num)⟩
  · intro ε hε
    have ht := moving_affine_two_jet_taylor F D (fun h=>(hF h).of_le (by norm_num)) hF03 hD
      hT a σ q a' σ' q' ha0 hs0 hq0 ha hs hq (closure Ω) hb.isCompact_closure ε hε
    simpa only [G,V,ha0,hs0,hq0,one_smul,add_zero,one_mul] using ht

end PlanarArxiv.Construction
