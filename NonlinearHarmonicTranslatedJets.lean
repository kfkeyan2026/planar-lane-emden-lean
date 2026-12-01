import LinearPlaneHarmonicJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
noncomputable section
open Set Filter Metric InnerProductSpace
open scoped Topology ContDiff
namespace RadialPower.NonlinearFixedPoint
open ProjectedLinear
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem harmonicOnNhd_translate {Ω:Set E} {f:E→ℝ}
    (hf:HarmonicOnNhd f Ω) (ξ:E) :
    HarmonicOnNhd (fun y=>f (ξ+y)) {y|ξ+y∈Ω} := by
  intro y hy
  have ht : ContDiff ℝ 2 (fun z:E=>ξ+z) := by fun_prop
  refine ⟨(hf _ hy).1.comp y ht.contDiffAt,?_⟩
  filter_upwards [((hf _ hy).2).comp_tendsto ht.continuous.continuousAt] with z hz
  change Laplacian.laplacian (fun w=>f (ξ+w)) z=0
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,iteratedFDeriv_comp_add_left]
  simpa only [Function.comp_apply,Pi.zero_apply,laplacian_eq_iteratedFDeriv_stdOrthonormalBasis] using hz

/-- Translating the genuine harmonic estimate changes neither its constant
nor the actual operator norms of the derivatives. -/
theorem physical_harmonic_uniform_two_jet_bound {R:ℝ} (hR:0<R) :
    ∃C:ℝ,0<C ∧ ∀(ξ:E) (f:E→ℝ) (M:ℝ),0≤M→
      HarmonicOnNhd f (ball ξ R)→(∀x∈ball ξ R,|f x|≤M)→
      ∀x∈closedBall ξ (R/4),ContDiffAt ℝ 2 f x ∧
        ∀n:ℕ,n≤2→‖iteratedFDeriv ℝ n f x‖≤C*M := by
  obtain ⟨C,hC,hb⟩ := plane_harmonic_uniform_two_jet_bound hR
  refine ⟨C,hC,?_⟩
  intro ξ f M hM hf hm x hx
  have ht : HarmonicOnNhd (fun y=>f (ξ+y)) (ball 0 R) := by
    intro y hy
    apply harmonicOnNhd_translate hf ξ
    simpa only [mem_ofPred_eq,mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
  have hmt : ∀y∈ball (0:E) R,|f (ξ+y)|≤M := by
    intro y hy
    apply hm
    simpa only [mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero] using hy
  have hx' : x-ξ∈closedBall (0:E) (R/4) := by
    simpa only [mem_closedBall,dist_eq_norm,sub_zero] using hx
  have hj := hb (fun y=>f (ξ+y)) M hM ht hmt (x-ξ) hx'
  have hin : x∈ball ξ R := by
    have hh:dist x ξ≤R/4 := hx
    change dist x ξ<R
    linarith
  refine ⟨(hf x hin).1,?_⟩
  intro n hn
  simpa only [iteratedFDeriv_comp_add_left,add_sub_cancel] using hj.2 n hn

end RadialPower.NonlinearFixedPoint
