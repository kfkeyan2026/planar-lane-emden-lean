import PaperTransportHarmonicC1Parameter

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace PlanarArxiv.Construction
open RadialPower RadialPower.Matching RadialPower.MatchingGreen RadialPower.Residual
open RadialPower.Transport RadialPower.Geometric PlanarPDE.NormalizedBoundary
open ProjectionWeak SignedGreen ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem harmonic_family_uniform_value_taylor
    {Ω:Set E} (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    (F:ℝ→E→ℝ) (D:E→ℝ) (H:ℝ→E→ℝ) (HD:E→ℝ)
    (hF:∀t,ContDiff ℝ 2 (F t)) (hD:ContDiff ℝ 2 D)
    (hlocal:∀ᶠ t in 𝓝 (0:ℝ),IsWeakHarmonic Ω (H t) ∧
      DeGiorgi.MemH01 (fun x=>H t x-F t x) Ω ∧ ContinuousOn (H t) (closure Ω))
    (hDw:IsWeakHarmonic Ω HD) (hDt:DeGiorgi.MemH01 (fun x=>HD x-D x) Ω)
    (hDc:ContinuousOn HD (closure Ω))
    (hT:∀ε:ℝ,0 < ε → ∀ᶠ t in 𝓝 (0:ℝ),∀x∈closure Ω,∀n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>F t y-F 0 y-t*D y) x‖≤ε*|t|) :
    ∀ε:ℝ,0 < ε → ∀ᶠ t in 𝓝 (0:ℝ),∀x∈closure Ω,
      |H t x-H 0 x-t*HD x|≤ε*|t| := by
  obtain ⟨C,hC,hbound⟩ := weak_two_jet_harmonic_C1_bound hΩ hb hgraph
  have hzero := hlocal.self_of_nhds
  intro ε hε
  filter_upwards [hlocal,hT (ε/C) (div_pos hε hC)] with t ht hTaylor
  let f:=fun x:E=>F t x-F 0 x-t*D x
  let R:=fun x:E=>H t x-H 0 x-t*HD x
  have hf : ContDiff ℝ 2 f := ((hF t).sub (hF 0)).sub (contDiff_const.mul hD)
  have hRc : ContinuousOn R (closure Ω) :=
    (ht.2.2.sub hzero.2.2).sub (continuousOn_const.mul hDc)
  have hRw : IsWeakHarmonic Ω R := by
    have hh := (ht.1.add hΩ (hzero.1.smul hΩ (-1))).add hΩ (hDw.smul hΩ (-t))
    simpa only [R,neg_mul,one_mul,sub_eq_add_neg] using hh
  have hRt : DeGiorgi.MemH01 (fun x=>R x-f x) Ω := by
    have hh := (ht.2.1.add (hzero.2.1.smul (-1))).add (hDt.smul (-t))
    convert hh using 1
    funext x
    dsimp [R,f]
    ring
  have hh := (hbound f hf ((ε/C)*|t|) (by positivity) hTaylor R hRw hRt hRc).2
  intro x hx
  have hxB := (le_add_of_nonneg_right (norm_nonneg _)).trans (hh x hx)
  have he : C*((ε/C)*|t|)=ε*|t| := by field_simp [hC.ne']
  simpa only [R,he] using hxB

end PlanarArxiv.Construction
