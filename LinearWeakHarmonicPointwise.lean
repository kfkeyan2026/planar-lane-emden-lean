import LinearWeakHarmonicMollification
import LinearHarmonicUniformLimit
import SignedGreenLogKernel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace
open scoped Topology ContDiff Convolution
namespace RadialPower.ProjectedLinear
open SignedGreen ProjectionBoundaryRegularity PartialApproxSupport
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Genuine interior regularity of a continuous distributionally harmonic
function, proved by compact-kernel smoothing and the Poisson uniform limit. -/
theorem continuous_weak_harmonicAt {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : Continuous u)
    (hw : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ω → (∫ y in Ω, u y * Laplacian.laplacian φ y) = 0)
    {c : E} (hc : c∈Ω) : HarmonicAt u c := by
  obtain ⟨a,ha,haΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hc)
  let R : ℝ := a/3
  have hR : 0<R := by dsimp [R]; positivity
  have hrad := (tendsto_shrinkingBump_rOut (d := 2)).eventually (gt_mem_nhds hR)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hrad
  let F (n : ℕ) := partialMollification u (n+N)
  have hFC (n : ℕ) : ContDiff ℝ ∞ (F n) :=
    (shrinkingBump (d := 2) (n+N)).hasCompactSupport_normed.contDiff_convolution_left
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (shrinkingBump (d := 2) (n+N)).contDiff_normed hu.locallyIntegrable
  have hFL (n : ℕ) (x : E) (hx : x∈ball c (2*R)) :
      Laplacian.laplacian (F n) x = 0 := by
    apply partialMollification_laplacian_zero hu.locallyIntegrable hw
    intro y hy
    apply haΩ
    have ht := dist_triangle y x c
    have hn := hN (n+N) (Nat.le_add_left N n)
    have hy' := mem_closedBall.mp hy
    have hx' := mem_ball.mp hx
    apply mem_closedBall.mpr
    dsimp [R] at hn hx'
    linarith
  let T : ℂ → E := fun z => c+planeComplex.symm z
  have hT : ContDiff ℝ ∞ T := contDiff_const.add planeComplex.symm.toContinuousLinearEquiv.contDiff
  have hdist (z : ℂ) : dist (T z) c = ‖z‖ := by
    simp [T,dist_eq_norm]
  have hcomplex (n : ℕ) : HarmonicOnNhd (F n ∘ T) (closedBall (0:ℂ) R) := by
    intro z hz
    have hzR : ‖z‖≤R := by simpa only [mem_closedBall,dist_zero_right] using hz
    refine ⟨((hFC n).comp hT).contDiffAt.of_le (by norm_cast),?_⟩
    have hzn : T z∈ball c (2*R) := by rw [mem_ball,hdist]; linarith
    filter_upwards [hT.continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds hzn)] with w hw
    change Laplacian.laplacian (F n ∘ T) w=0
    have he := planeComplex.symm.laplacian_comp (fun x => F n (c+x)) w
    change Laplacian.laplacian (F n ∘ T) w =
      Laplacian.laplacian (fun x => F n (c+x)) (planeComplex.symm w) at he
    rw [he]
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
      iteratedFDeriv_comp_add_left]
    simpa only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis] using hFL n (T w) hw
  have hlim : TendstoUniformlyOn F u atTop (closedBall c R) :=
    (partialMollification_uniform_closedBall hu c R).seq_tendstoUniformlyOn
      (fun n => n+N) (tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id)
  have hlimC : TendstoUniformlyOn (fun n => F n ∘ T) (u ∘ T)
      atTop (closedBall (0:ℂ) R) := (hlim.comp T).mono (by
    intro z hz
    change T z∈closedBall c R
    rw [mem_closedBall,hdist]
    simpa only [mem_closedBall,dist_zero_right] using hz)
  have hreg := (harmonicOnNhd_uniform_limit_disk hR (hu.comp hT.continuous)
    hcomplex hlimC) 0 (mem_ball_self hR)
  let S : E → ℂ := fun x => planeComplex (x-c)
  have hS : ContDiff ℝ 2 S :=
    planeComplex.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const)
  have hS0 : S c=0 := by simp [S]
  have hregS : ContDiffAt ℝ 2 (u ∘ T) (S c) := by rw [hS0]; exact hreg.1
  have hback := hregS.comp c hS.contDiffAt
  have he : (u ∘ T) ∘ S=u := by ext x; simp [T,S,Function.comp_def]
  have hC2 : ContDiffAt ℝ 2 u c := by rwa [he] at hback
  refine ⟨hC2,?_⟩
  have hSt : Tendsto S (𝓝 c) (𝓝 (0:ℂ)) := by
    simpa only [hS0] using (hS.continuous.continuousAt (x:=c)).tendsto
  filter_upwards [hSt.eventually hreg.2] with y hy
  have hchain := planeComplex.laplacian_comp (u ∘ T) (y-c)
  have hfun : (u ∘ T) ∘ planeComplex = fun x : E => u (c+x) := by
    ext x
    simp [T,Function.comp_def]
  rw [hfun] at hchain
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_add_left] at hchain
  have hcy : c+(y-c)=y := by abel
  rw [hcy] at hchain
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis] at hy
  simpa only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,Pi.zero_apply] using hchain.trans hy

end RadialPower.ProjectedLinear

