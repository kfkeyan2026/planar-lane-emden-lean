import PaperNonlinearNormalizedBackgroundFormula
import ResidualAmplitudeLower
import ProjectionPhysicalScales

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
noncomputable section
open PlanarPDE.NormalizedBoundary
open RadialPower RadialPower.NonlinearFixedPoint RadialPower.ReducedEquations
open scoped NNReal
open Set Filter Metric InnerProductSpace RadialShooting
open scoped Topology ContDiff BigOperators
namespace PlanarArxiv.Construction
open LinearInverse Residual ProjectedLinear ProjectionCell ProjectionSpatial Geometric Matching
  MatchingGreen ProjectionWeak ProjectionBoundaryRegularity.ClassicalBridge
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The true normalized background error has first and second derivatives
of size O(delta), uniformly before all actual backgrounds and centers. -/
theorem uniform_normalized_background_error_jets {N:ℕ} {Ω:Set E}
    (hΩ:IsOpen Ω) (hb:Bornology.IsBounded Ω)
    (hgraph:∀x∈frontier Ω,C2GraphBoundaryAt Ω x)
    {k₀ k₁ m l u ρ H Cg Cr R:ℝ}
    (hJ:ExpansionParameterInterval k₀ k₁ m l u) (hk₀:0<k₀) (hk:k₀≤k₁)
    (hm : 2 < m) (hρ:0<ρ) (hH:0≤H) (hCg:0≤Cg) (hCr:0≤Cr)
    {K:Set (Fin N→E)}
    (hinside:∀ξ∈K,∀i,ball (ξ i) (4*ρ)⊆Ω)
    (hsep:∀ξ∈K,∀i j,i≠j→Disjoint (ball (ξ i) (4*ρ)) (ball (ξ j) (4*ρ)))
    (hR:0<R) :
    ∃P C:ℝ,0<P ∧ 0<C ∧
      ∀d:ActualLinearBackground hΩ hb hgraph k₀ k₁ ρ H Cg Cr m K,P≤d.p→∀i,
      let L:=d.p*concentrationRate d.κ+(d.z i).1
      let δ:=Real.exp (-L)
      let A:=amplitudeU d.p (d.κ*d.p) L
      let B:=amplitudeV d.p (d.κ*d.p) L
      let eU:=fun y:E=>(d.κ*d.p/A)*d.localBackgroundRemainderU i (d.ξ i+δ•y)
      let eV:=fun y:E=>(d.p/B)*d.localBackgroundRemainderV i (d.ξ i+δ•y)
      δ≤1 ∧ (∀y∈closedBall (0:E) (2*R),d.ξ i+δ•y∈closedBall (d.ξ i) (ρ/2)) ∧
      MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (2*R)) Ω ∧
      ContDiffOn ℝ 2 eU (ball 0 (2*R)) ∧ ContDiffOn ℝ 2 eV (ball 0 (2*R)) ∧
      ∀y∈closedBall (0:E) (2*R),∀n:ℕ,1≤n→n≤2→
        ‖iteratedFDeriv ℝ n eU y‖+‖iteratedFDeriv ℝ n eV y‖≤C*δ := by
  obtain ⟨P₀,D,hP₀,hD,hjets⟩ := ActualLinearBackground.uniform_localBackgroundRemainders_jets
    (hΩ:=hΩ) (hb:=hb) (hgraph:=hgraph) hJ hk₀ hk hm hρ hH hCg hCr hinside hsep
  have hlam : 0<k₀/(2*(1+k₁)) :=
    (concentrationRate_compact_bounds hk₀ (show k₀∈Icc k₀ k₁ from ⟨le_rfl,hk⟩)).1
  obtain ⟨PS,hPS,hScale⟩ := uniform_physical_scale_small (d:=min 1 (ρ/(4*R))) («E»:=H)
    hlam (lt_min (by norm_num) (by positivity))
  let b₀ := Real.exp (-(2*H+2/k₀+2*k₁+1))
  have hb₀:0<b₀ := Real.exp_pos _
  have hlow := (uniform_compact_amplitude_lower k₀ k₁ H hk₀ hk hH).2
  have hk₁:0<k₁ := hk₀.trans_le hk
  refine ⟨P₀+PS+2+2/k₀,(k₁+1)*D/b₀,by positivity,by positivity,?_⟩
  intro d hp i L δ A B eU eV
  have hdiv:0<2/k₀ := by positivity
  have hp₀:P₀≤d.p := by linarith
  have hpS:PS≤d.p := by linarith
  have hp0:0<d.p := by linarith [d.hp]
  have hp₂:2≤d.p := by linarith [div_pos (by norm_num : (0:ℝ)<2) hk₀]
  have hq₂:2≤d.κ*d.p := by
    have hkp : 2/k₀≤d.p := by linarith
    have hkp' := (div_le_iff₀ hk₀).mp hkp
    nlinarith [mul_le_mul_of_nonneg_right d.hκ.1 hp0.le]
  have hδ:0<δ := Real.exp_pos _
  have hA:0<A := Real.exp_pos _
  have hB:0<B := Real.exp_pos _
  have hdsmall : δ ≤ min 1 (ρ/(4*R)) :=
    (hScale d.p (concentrationRate d.κ) (d.z i).1 hpS
      (concentrationRate_compact_bounds hk₀ d.hκ).2.1 (d.hz i).1).2
  have hd1 : δ≤1 := hdsmall.trans (min_le_left _ _)
  have hdρ : δ*(4*R)≤ρ := (le_div_iff₀ (show 0<4*R by positivity)).mp
    (hdsmall.trans (min_le_right _ _))
  have hpoint : ∀y∈closedBall (0:E) (2*R),d.ξ i+δ•y∈closedBall (d.ξ i) (ρ/2) := by
    intro y hy
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    have hyR:‖y‖≤2*R := by simpa only [mem_closedBall,dist_zero_right] using hy
    nlinarith [mul_le_mul_of_nonneg_left hyR hδ.le]
  have hmap : MapsTo (fun y:E=>d.ξ i+δ•y) (ball 0 (2*R)) Ω := by
    intro y hy
    apply hinside d.ξ d.hξ i
    have hh : dist (d.ξ i+δ•y) (d.ξ i)≤ρ/2 := hpoint y (ball_subset_closedBall hy)
    change dist (d.ξ i+δ•y) (d.ξ i)<4*ρ
    linarith
  have ht:ContDiff ℝ 2 (fun y:E=>d.ξ i+δ•y) := by fun_prop
  have hU : ContDiffOn ℝ 2 eU (ball 0 (2*R)) :=
    contDiffOn_const.mul ((d.localBackgroundRemainders_contDiffOn i).1.comp ht.contDiffOn hmap)
  have hV : ContDiffOn ℝ 2 eV (ball 0 (2*R)) :=
    contDiffOn_const.mul ((d.localBackgroundRemainders_contDiffOn i).2.comp ht.contDiffOn hmap)
  refine ⟨hd1,hpoint,hmap,hU,hV,?_⟩
  have haLow : b₀≤A ∧ b₀≤B := hlow d.p d.κ (concentrationRate d.κ) (d.z i).1
    hp₂ hq₂ d.hκ ((concentrationRate_compact_bounds hk₀ d.hκ).1.trans_le
      (concentrationRate_compact_bounds hk₀ d.hκ).2.1).le (d.hz i).1
  let T:=(k₁+1)*d.p/b₀
  have hT:0<T := by dsimp [T]; positivity
  have hq0:0<d.κ*d.p := by linarith [d.hq]
  have hcoefU : d.κ*d.p/A≤T :=
    (div_le_div_of_nonneg_left hq0.le hb₀ haLow.1).trans
      (div_le_div_of_nonneg_right (by nlinarith [d.hκ.2]) hb₀.le)
  have hcoefV : d.p/B≤T :=
    (div_le_div_of_nonneg_left hp0.le hb₀ haLow.2).trans
      (div_le_div_of_nonneg_right (by nlinarith) hb₀.le)
  intro y hy n hn hn2
  have hpow:δ^n≤δ := by
    interval_cases n
    · simp
    · nlinarith [hδ.le,hd1]
  have hu := norm_iteratedFDeriv_positive_affine_rescale (d.localBackgroundRemainderU i)
    (d.ξ i) hδ (div_pos hq0 hA) n y
  have hv := norm_iteratedFDeriv_positive_affine_rescale (d.localBackgroundRemainderV i)
    (d.ξ i) hδ (div_pos hp0 hB) n y
  change ‖iteratedFDeriv ℝ n eU y‖=_ at hu
  change ‖iteratedFDeriv ℝ n eV y‖=_ at hv
  rw [hu,hv]
  have hcu := mul_le_mul hcoefU hpow (pow_nonneg hδ.le _) hT.le
  have hcv := mul_le_mul hcoefV hpow (pow_nonneg hδ.le _) hT.le
  have hbound := hjets d hp₀ i (d.ξ i+δ•y) (hpoint y hy) n hn hn2
  calc
    _ ≤ (T*δ)*(‖iteratedFDeriv ℝ n (d.localBackgroundRemainderU i) (d.ξ i+δ•y)‖+
        ‖iteratedFDeriv ℝ n (d.localBackgroundRemainderV i) (d.ξ i+δ•y)‖) := by
      nlinarith only [mul_le_mul_of_nonneg_right hcu (norm_nonneg
        (iteratedFDeriv ℝ n (d.localBackgroundRemainderU i) (d.ξ i+δ•y))),
        mul_le_mul_of_nonneg_right hcv (norm_nonneg
        (iteratedFDeriv ℝ n (d.localBackgroundRemainderV i) (d.ξ i+δ•y)))]
    _ ≤ (T*δ)*(D/d.p) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((k₁+1)*D/b₀)*δ := by dsimp [T]; field_simp

end PlanarArxiv.Construction
