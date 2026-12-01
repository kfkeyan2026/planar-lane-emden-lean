import TransportHarmonicUniformTaylor
import NonlinearHarmonicTranslatedJets

set_option warningAsError true
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Metric MeasureTheory InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.ReducedEquations
open Transport ProjectionWeak SignedGreen NonlinearFixedPoint
  ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The same harmonic family has a uniform first spatial jet Taylor
remainder. The parameter derivative is the actual weak harmonic lifting. -/
theorem harmonic_family_uniform_first_jet_taylor
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hgraph : ∀x∈frontier Ω,C4GraphBoundaryAt Ω x)
    (F : ℝ→E→ℝ) (D : E→ℝ) (H : ℝ→E→ℝ) (HD : E→ℝ)
    (hF : ∀t,ContDiff ℝ 2 (F t)) (hD : ContDiff ℝ 2 D)
    (hlocal : ∀ᶠt in 𝓝 (0:ℝ),IsWeakHarmonic Ω (H t) ∧
      DeGiorgi.MemH01 (fun x=>H t x-F t x) Ω ∧ ContDiffOn ℝ 1 (H t) (closure Ω))
    (hDw : IsWeakHarmonic Ω HD) (hDt : DeGiorgi.MemH01 (fun x=>HD x-D x) Ω)
    (hHD : ContDiffOn ℝ 1 HD (closure Ω))
    (hT : ∀ε:ℝ,0<ε → ∀ᶠt in 𝓝 (0:ℝ),∀x∈closure Ω,∀n:ℕ,n≤2 →
      ‖iteratedFDeriv ℝ n (fun y=>F t y-F 0 y-t*D y) x‖≤ε*|t|) :
    ∀ε:ℝ,0<ε → ∀ᶠt in 𝓝 (0:ℝ),∀x∈Ω,
      ‖fderiv ℝ (H t) x-fderiv ℝ (H 0) x-t • fderiv ℝ HD x‖≤ε*|t| := by
  obtain ⟨C,hC,hbound⟩ := weak_two_jet_harmonic_C1_bound hΩ hb hgraph
  have hzero := hlocal.self_of_nhds
  intro ε hε
  filter_upwards [hlocal,hT (ε/C) (div_pos hε hC)] with t ht hTaylor
  let f := fun x:E=>F t x-F 0 x-t*D x
  let R := fun x:E=>H t x-H 0 x-t*HD x
  have hf : ContDiff ℝ 2 f := ((hF t).sub (hF 0)).sub (contDiff_const.mul hD)
  have hRc : ContinuousOn R (closure Ω) :=
    (ht.2.2.continuousOn.sub hzero.2.2.continuousOn).sub (continuousOn_const.mul hHD.continuousOn)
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
  have hnh : closure Ω∈𝓝 x := mem_of_superset (hΩ.mem_nhds hx) subset_closure
  have hdt := ((ht.2.2 x (subset_closure hx)).contDiffAt hnh).differentiableAt (by norm_num)
  have hd0 := ((hzero.2.2 x (subset_closure hx)).contDiffAt hnh).differentiableAt (by norm_num)
  have hdD := ((hHD x (subset_closure hx)).contDiffAt hnh).differentiableAt (by norm_num)
  have he : fderivWithin ℝ R (closure Ω) x =
      fderiv ℝ (H t) x-fderiv ℝ (H 0) x-t • fderiv ℝ HD x := by
    rw [fderivWithin_of_mem_nhds hnh]
    exact ((hdt.hasFDerivAt.sub hd0.hasFDerivAt).sub (hdD.hasFDerivAt.const_smul t)).fderiv
  have hxB := (le_add_of_nonneg_left (abs_nonneg _)).trans (hh x (subset_closure hx))
  rw [he] at hxB
  have hs : C*((ε/C)*|t|)=ε*|t| := by field_simp [hC.ne']
  simpa only [hs] using hxB

/-- A fixed interior margin supplies genuine base Hessian bounds from the
actual harmonic value bound, uniformly over all observation points. -/
theorem harmonic_interior_two_jets {r : ℝ} (hr : 0<r) :
    ∃C:ℝ,0<C ∧ ∀(Ω:Set E) (H:E→ℝ) (M:ℝ),0≤M →
      HarmonicOnNhd H Ω → (∀y∈Ω,|H y|≤M) →
      ∀x:E,ball x r⊆Ω → ContDiffAt ℝ 2 H x ∧
        ∀n:ℕ,n≤2 → ‖iteratedFDeriv ℝ n H x‖≤C*M := by
  obtain ⟨C,hC,hjets⟩ := physical_harmonic_uniform_two_jet_bound hr
  refine ⟨C,hC,?_⟩
  intro Ω H M hM hH hbound x hx
  exact hjets x H M hM (fun y hy=>hH y (hx hy))
    (fun y hy=>hbound y (hx hy)) x (mem_closedBall_self (by positivity))

end RadialPower.ReducedEquations
